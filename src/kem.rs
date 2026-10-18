//! This file implements the IND-CCA-secure Kopis KEM scheme

use crate::{
    consts::{DOMSEP_FO, DOMSEP_NOREJECT},
    pke::{
        self, PkePublicKey, PkeSecretKey, ciphertext_len, expand_secret_key, max_ciphertext_len,
    },
    turboshake256_hash,
};

use rand_core::CryptoRng;
use subtle::{ConditionallySelectable, ConstantTimeEq};
use turboshake::CTurboShake256;
use turboshake::digest::{ExtendableOutput, Update, XofReader};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

/// A public key for the Kopis KEM
#[derive(Clone)]
pub struct KemPublicKey<const L: usize> {
    /// The PKE public key
    pke_pk: PkePublicKey<L>,
    /// The hash of `pke_pk`
    hash_pke_pk: [u8; 32],
}

impl<const L: usize> KemPublicKey<L> {
    pub const SERIALIZED_LEN: usize = PkePublicKey::<L>::SERIALIZED_LEN;

    /// Serializes just `pke_pk`
    pub(crate) fn serialize(&self, out_buf: &mut [u8]) {
        self.pke_pk.serialize(out_buf);
    }

    /// Deserializes from `pke_pk`, and recomputes `hash_pke_pk`
    pub(crate) fn from_bytes_inner(bytes: &[u8]) -> Self {
        let pke_pk = PkePublicKey::from_bytes(bytes);
        let hash_pke_pk = pke_pk.hash();

        KemPublicKey {
            pke_pk,
            hash_pke_pk,
        }
    }
}

/// A shared secret of a KEM execution. This is just a `[u8; 32]` that zeroes itself from memory
/// when it goes out of scope.
#[derive(ZeroizeOnDrop)]
pub struct SharedSecret([u8; 32]);

impl SharedSecret {
    /// Returns the shared secret as a slice
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl ConstantTimeEq for SharedSecret {
    fn ct_eq(&self, other: &Self) -> subtle::Choice {
        self.0.ct_eq(&other.0)
    }
}

/// A secret key for the Kopis KEM
// This struct stores the expanded form for efficiency (avoiding re-expansion on every
// decapsulation).
#[derive(ZeroizeOnDrop)]
pub struct KemSecretKey<const L: usize> {
    /// The 32-byte seed (the canonical secret key, used for serialization)
    seed: [u8; 32],
    /// Used for deriving pseudorandom shared secrets when decap fails
    z: [u8; 32],
    /// The PKE secret key (expanded from seed)
    pke_sk: PkeSecretKey<L>,
    /// The KEM public key corresponding to this secret key
    #[zeroize(skip)] // Skip the expensive zeroization since kem_pk is public
    pub(crate) kem_pk: KemPublicKey<L>,
}

impl<const L: usize> KemSecretKey<L> {
    /// Expands a secret key from its 32-byte seed form
    pub(crate) fn expand_from_seed<const MU: usize>(seed: &[u8; 32]) -> KemSecretKey<L> {
        let (pke_sk, z, pke_pk, hash_pke_pk) = expand_secret_key::<L, MU>(seed);
        let kem_pk = KemPublicKey {
            pke_pk,
            hash_pke_pk,
        };

        KemSecretKey {
            seed: *seed,
            z,
            pke_sk,
            kem_pk,
        }
    }

    /// Generates a fresh secret key
    pub(crate) fn generate_inner<const MU: usize>(rng: &mut impl CryptoRng) -> KemSecretKey<L> {
        let mut seed = [0u8; 32];
        rng.fill_bytes(&mut seed);
        let out = Self::expand_from_seed::<MU>(&seed);

        seed.zeroize();
        out
    }

    /// Returns the 32-byte serialized secret key
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.seed
    }
}

/// Encapsulates a shared secret to the given public key using the given `randomness`.
/// Returns the shared secret. `out_buf` MUST have length `ciphertext_len::<L, T>()`.
// From the spec:
// fn KemEncap(
//   randomness: [u8; 32],
//   pk: [u8; PK_SIZE]
// ) -> ([u8; 32], [u8; CT_SIZE]):
//   # Derive the output key and encryption randomness
//   let pkh = TurboSHAKE256(pk, 32, DOMSEP_PKHASH)
//   let b = TurboSHAKE256(randomness || pkh, 64, DOMSEP_FO)
//   let (k, r) = (b[..32], b[32..])
//
//   # Encrypt to pk. `randomness` is itself the message
//   let ct = PkeEncrypt(r, pk, randomness)
//
//   return (k, ct)
pub(crate) fn encap_deterministic<const L: usize, const MU: usize, const T: usize>(
    randomness: &[u8; 32],
    kem_pk: &KemPublicKey<L>,
    out_buf: &mut [u8],
) -> SharedSecret {
    let pk = &kem_pk.pke_pk;
    let pkh = &kem_pk.hash_pke_pk;

    let mut k = Zeroizing::new([0u8; 32]);
    let mut r = Zeroizing::new([0u8; 32]);

    let mut xof = {
        let mut hasher = CTurboShake256::<DOMSEP_FO>::default();
        hasher.update(randomness);
        hasher.update(pkh);
        hasher.finalize_xof()
    };
    xof.read(&mut *k);
    xof.read(&mut *r);

    pke::encrypt_deterministic::<L, MU, T>(&r, pk, randomness, out_buf);

    SharedSecret(*k)
}

/// Decapsulates a shared secret from the given ciphertext and secret key.
/// Returns the shared secret or a pseudorandom value if the ciphertext is invalid.
/// `ct` MUST have length `ciphertext_len::<L, T>()`.
// From the spec:
// fn KemDecap(sk: [u8; 32], ct: [u8; CT_SIZE]) -> [u8; 32]:
//   let (_, z, pk, pkh) = ExpandSecretKey(sk)
//
//   let randomness = PkeDecrypt(sk, ct)
//   let b = TurboSHAKE256(randomness || pkh, 64, DOMSEP_FO)
//   let (k, rprime) = (b[..32], b[32..])
//   let cprime = PkeEncrypt(rprime, pk, randomness)
//
//   if ct == cprime:
//     return k
//   else:
//     return TurboSHAKE256(z || ct, 32, DOMSEP_NOREJECT)
pub fn decap<const L: usize, const MU: usize, const T: usize>(
    sk: &KemSecretKey<L>,
    ct: &[u8],
) -> SharedSecret {
    assert_eq!(ct.len(), ciphertext_len::<L, T>());

    let z = &sk.z;
    let pk = &sk.kem_pk.pke_pk;
    let pkh = &sk.kem_pk.hash_pke_pk;

    let randomness = Zeroizing::new(pke::decrypt::<L, T>(&sk.pke_sk, ct));

    let mut k = Zeroizing::new([0u8; 32]);
    let mut rprime = Zeroizing::new([0u8; 32]);

    let mut xof = {
        let mut hasher = CTurboShake256::<DOMSEP_FO>::default();
        hasher.update(&*randomness);
        hasher.update(pkh);
        hasher.finalize_xof()
    };
    xof.read(&mut *k);
    xof.read(&mut *rprime);

    let mut buf = Zeroizing::new([0u8; max_ciphertext_len()]);
    let cprime = &mut buf[..ciphertext_len::<L, T>()];
    pke::encrypt_deterministic::<L, MU, T>(&rprime, pk, &randomness, cprime);

    let reject_val = Zeroizing::new(turboshake256_hash::<DOMSEP_NOREJECT>(z, ct));

    // Constant-time select: return k if ct == cprime, else return reject_val
    let ct_matched = cprime.ct_eq(ct);
    let ss = <[u8; 32]>::conditional_select(&reject_val, &k, ct_matched);
    SharedSecret(ss)
}

#[cfg(test)]
mod test {
    use super::*;
    use crate::consts::*;

    use rand::Rng;
    use subtle::ConstantTimeEq;

    #[test]
    fn kopis512_kem_roundtrip() {
        test_encap_decap::<KOPIS512_L, KOPIS512_MU, KOPIS512_T>();
    }

    #[test]
    fn kopis768_kem_rountrip() {
        test_encap_decap::<KOPIS768_L, KOPIS768_MU, KOPIS768_T>();
    }

    #[test]
    fn kopis1024_kem_roundtrip() {
        test_encap_decap::<KOPIS1024_L, KOPIS1024_MU, KOPIS1024_T>();
    }

    /// Tests that shared secrets of honest KEM exchanges are equal, and mauled
    /// ciphertexts yield unequal shared secrets
    fn test_encap_decap<const L: usize, const MU: usize, const T: usize>() {
        let mut rng = rand::rng();
        let mut backing_buf = [0u8; max_ciphertext_len()];

        for _ in 0..100 {
            let sk = KemSecretKey::<L>::generate_inner::<MU>(&mut rng);
            let pk = &sk.kem_pk;
            let ct_buf = &mut backing_buf[..ciphertext_len::<L, T>()];

            let randomness: [u8; 32] = rng.random();
            let ss1 = encap_deterministic::<L, MU, T>(&randomness, pk, ct_buf);
            let ss2 = decap::<L, MU, T>(&sk, ct_buf);
            assert!(bool::from(ss1.ct_eq(&ss2)));

            // Check that the Fujisaki-Okamoto transform was implemented properly. That is, a
            // perturbed ciphertext should yield a secret key that is totally unguessable to the
            // encapsulator
            let perturbed_ct = ct_buf;
            // XOR the ciphertext with a random (nonzero) byte in a random location
            let idx = (rng.random::<u32>() as usize) % perturbed_ct.len();
            let byte = loop {
                let b = rng.random::<u8>();
                if b != 0 {
                    break b;
                }
            };
            perturbed_ct[idx] ^= byte;
            // Decapsulate the perturbed ciphertext
            let ss1 = decap::<L, MU, T>(&sk, perturbed_ct);
            // Try to guess what the decapsulation would be. If we messed up the F-O transform
            // and returned k regardless of the equality check, the adversary (who knows
            // randomness and pk) could compute k.
            let ss2 =
                recompute_shared_secret_for_pertrubed_ciphertext::<L, MU, T>(&randomness, &pk);
            assert!(bool::from(ss1.ct_ne(&ss2)));
        }
    }

    /// Model an adversary who has encapsulated a value to a given public key and has perturbed the
    /// ciphertext. If Fujisaki-Okamoto is not implemented, they could predict the shared secret
    /// by recomputing k from the randomness and public key hash.
    pub(crate) fn recompute_shared_secret_for_pertrubed_ciphertext<
        const L: usize,
        const MU: usize,
        const T: usize,
    >(
        randomness: &[u8; 32],
        kem_pk: &KemPublicKey<L>,
    ) -> SharedSecret {
        // Recompute pkh
        let hash_pke_pk = kem_pk.pke_pk.hash();

        // k || r = TurboSHAKE256(randomness || pkh, 64, DOMSEP_FO)
        let mut k = [0u8; 32];

        let mut xof = {
            let mut hasher = CTurboShake256::<DOMSEP_FO>::default();
            hasher.update(randomness);
            hasher.update(&hash_pke_pk);
            hasher.finalize_xof()
        };
        xof.read(&mut k);

        SharedSecret(k)
    }
}
