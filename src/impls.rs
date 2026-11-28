//! This file implements the external-facing API of our KEM

use crate::{
    consts::*,
    kem::{KemPublicKey, KemSecretKey, SharedSecret},
    pke::{ciphertext_len, expand_secret_key},
};

// Defines a Kopis variant. There's the core implementation, which is verified by Lean. Wrapping
// that is the `kem_traits` module, which is what we expose to users.
macro_rules! variant_impl {
    (
        $variant_name:ident,
        $kem_name:ident,
        $mod_doc:expr,
        $ciphertext_len_name:ident,
        $pubkey_len_name:ident,
        $ct_size:ty,
        $pk_size:ty,
        $variant_ell:expr,
        $variant_mu:expr,
        $variant_modt_bits:expr
    ) => {
        #[doc = $mod_doc]
        pub mod $variant_name {
            use super::*;

            // The NTT's products are exact only while ℓ·256·(2^13 − 1)·(μ/2) is within the CRT
            // range; see `crate::arithmetic::ntt_arith`.
            const _: () = assert!(
                $variant_ell * RING_DEG * ((1 << 13) - 1) * ($variant_mu / 2)
                    <= crate::arithmetic::ntt_crt::CRT_Q_HALF as usize
            );

            /// A secret key, or "decapsulation key", for this KEM
            pub type DecapsulationKey = KemSecretKey<$variant_ell>;

            /// A public key, or "encapsulation key", for this KEM
            pub type EncapsulationKey = KemPublicKey<$variant_ell>;

            /// The length of a ciphertext, or "encapsulated key", for this KEM
            pub(crate) const $ciphertext_len_name: usize =
                ciphertext_len::<$variant_ell, $variant_modt_bits>();

            /// The length of a public key, or "encapsulation key", for this KEM
            pub(crate) const $pubkey_len_name: usize = KemPublicKey::<$variant_ell>::SERIALIZED_LEN;

            impl DecapsulationKey {
                /// Expands a secret key from its 32-byte serialization
                pub(crate) fn from_bytes(sk: &[u8; 32]) -> Self {
                    let (pke_sk, z, pke_pk, hash_pke_pk) =
                        expand_secret_key::<$variant_ell, $variant_mu>(sk);
                    let kem_pk = KemPublicKey {
                        pke_pk,
                        hash_pke_pk,
                    };

                    KemSecretKey {
                        seed: *sk,
                        z,
                        pke_sk,
                        kem_pk,
                    }
                }
            }

            // Lets tests generic over `L` construct keys, via a trait bound
            #[cfg(test)]
            impl From<&[u8; 32]> for DecapsulationKey {
                fn from(sk: &[u8; 32]) -> Self {
                    Self::from_bytes(sk)
                }
            }

            impl DecapsulationKey {
                /// Returns the public key corresponding to this secret key
                pub(crate) fn public_key(&self) -> &EncapsulationKey {
                    &self.kem_pk
                }

                /// Decapsulates an encapsulated key and returns the resulting shared secret. If
                /// the encapsulated key is invalid, then the shared secret will be pseudorandom
                /// garbage.
                pub(crate) fn decapsulate(
                    &self,
                    encapsulated_key: &[u8; $ciphertext_len_name],
                ) -> SharedSecret {
                    crate::kem::decap::<$variant_ell, $variant_mu, $variant_modt_bits>(
                        &self,
                        encapsulated_key,
                    )
                }
            }

            impl EncapsulationKey {
                /// Serializes this public key to bytes
                pub(crate) fn to_bytes(&self) -> [u8; $pubkey_len_name] {
                    let mut buf = [0u8; $pubkey_len_name];
                    self.serialize(&mut buf);
                    buf
                }

                /// Deserializes a public key from bytes
                pub(crate) fn from_bytes(bytes: &[u8; $pubkey_len_name]) -> Self {
                    Self::from_bytes_inner(bytes)
                }

                /// Like `encapsulate_deterministic`, but with plain array types
                pub(crate) fn encapsulate_deterministic_inner(
                    &self,
                    randomness: &[u8; 32],
                ) -> ([u8; $ciphertext_len_name], SharedSecret) {
                    let mut ct = [0u8; $ciphertext_len_name];
                    let ss = crate::kem::encap_deterministic::<
                        $variant_ell,
                        $variant_mu,
                        $variant_modt_bits,
                    >(randomness, &self, &mut ct);

                    (ct, ss)
                }
            }

            #[doc = $mod_doc]
            #[derive(Debug, Default, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
            pub struct $kem_name;

            // Aeneas can't extract the `kem` traits, so the Lean extraction excludes this module
            mod kem_impls {
                use super::*;
                use kem::{
                    Ciphertext, Decapsulate, Decapsulator, Encapsulate, Generate, Kem, Key,
                    KeyExport, KeyInit, KeySizeUser, SharedKey, TryKeyInit,
                    common::{
                        array::Array,
                        rand_core::{CryptoRng, TryCryptoRng},
                    },
                    consts::U32,
                };
                use zeroize::Zeroizing;

                impl EncapsulationKey {
                    /// Encapsulates a shared secret using the given 32-byte `randomness`. This is
                    /// deterministic given `randomness`, and is primarily useful for testing and
                    /// known-answer test (KAT) vectors.
                    pub fn encapsulate_deterministic(
                        &self,
                        randomness: &[u8; 32],
                    ) -> (Ciphertext<$kem_name>, SharedKey<$kem_name>) {
                        let (ct, ss) = self.encapsulate_deterministic_inner(randomness);
                        (Array(ct), Array(*ss.as_bytes()))
                    }
                }

                impl Kem for $kem_name {
                    type DecapsulationKey = DecapsulationKey;
                    type EncapsulationKey = EncapsulationKey;
                    type SharedKeySize = U32;
                    type CiphertextSize = $ct_size;
                }

                // Decapsulation keys are (de)serialized as their 32-byte seed
                impl KeySizeUser for DecapsulationKey {
                    type KeySize = U32;
                }

                impl KeyInit for DecapsulationKey {
                    fn new(seed: &Key<Self>) -> Self {
                        Self::from_bytes(&seed.0)
                    }
                }

                impl KeyExport for DecapsulationKey {
                    fn to_bytes(&self) -> Key<Self> {
                        Array(*self.as_bytes())
                    }
                }

                impl Generate for DecapsulationKey {
                    fn try_generate_from_rng<R: TryCryptoRng + ?Sized>(
                        rng: &mut R,
                    ) -> Result<Self, R::Error> {
                        let mut seed = Zeroizing::new([0u8; 32]);
                        rng.try_fill_bytes(&mut *seed)?;
                        Ok(Self::from_bytes(&seed))
                    }
                }

                impl Decapsulator for DecapsulationKey {
                    type Kem = $kem_name;

                    fn encapsulation_key(&self) -> &EncapsulationKey {
                        self.public_key()
                    }
                }

                impl Decapsulate for DecapsulationKey {
                    fn decapsulate(&self, ct: &Ciphertext<$kem_name>) -> SharedKey<$kem_name> {
                        Array(*Self::decapsulate(self, &ct.0).as_bytes())
                    }
                }

                impl KeySizeUser for EncapsulationKey {
                    type KeySize = $pk_size;
                }

                impl KeyInit for EncapsulationKey {
                    fn new(key: &Key<Self>) -> Self {
                        Self::from_bytes(&key.0)
                    }
                }

                impl TryKeyInit for EncapsulationKey {
                    fn new(key: &Key<Self>) -> Result<Self, kem::InvalidKey> {
                        Ok(<Self as KeyInit>::new(key))
                    }
                }

                impl KeyExport for EncapsulationKey {
                    fn to_bytes(&self) -> Key<Self> {
                        Array(Self::to_bytes(self))
                    }
                }

                impl Encapsulate for EncapsulationKey {
                    type Kem = $kem_name;

                    fn encapsulate_with_rng<R: CryptoRng + ?Sized>(
                        &self,
                        rng: &mut R,
                    ) -> (Ciphertext<$kem_name>, SharedKey<$kem_name>) {
                        let mut randomness = Zeroizing::new([0u8; 32]);
                        rng.fill_bytes(&mut *randomness);
                        self.encapsulate_deterministic(&randomness)
                    }
                }

                impl core::fmt::Debug for EncapsulationKey {
                    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                        f.debug_tuple("EncapsulationKey")
                            .field(&Self::to_bytes(self))
                            .finish()
                    }
                }

                /// Basic test that keygen, encap, decap, ser, and deser work via the `kem` traits
                #[test]
                fn test_api() {
                    let (dk, ek) = $kem_name::generate_keypair();

                    // Round-trip both keys through their serializations
                    let dk_bytes = KeyExport::to_bytes(&dk);
                    let dk2 = DecapsulationKey::new(&dk_bytes);
                    let ek2 = dk2.encapsulation_key();
                    let ek_bytes = KeyExport::to_bytes(&ek);
                    assert_eq!(&<EncapsulationKey as KeyInit>::new(&ek_bytes), ek2);

                    let (ct, ss) = ek.encapsulate();
                    assert_eq!(Decapsulate::decapsulate(&dk, &ct), ss);
                    assert_eq!(dk.decapsulate_slice(&ct).unwrap(), ss);
                }
            }
        }
    };
}

variant_impl!(
    kopis512,
    Kopis512,
    "Kopis-512 is designed to have security close to that of AES-128",
    KOPIS512_CIPHERTEXT_LEN,
    KOPIS512_PUBKEY_LEN,
    kem::consts::U736,
    kem::consts::U672,
    KOPIS512_L,
    KOPIS512_MU,
    KOPIS512_T
);

variant_impl!(
    kopis768,
    Kopis768,
    "Kopis-768 is designed to have security close to that of AES-192",
    KOPIS768_CIPHERTEXT_LEN,
    KOPIS768_PUBKEY_LEN,
    hybrid_array::sizes::U1088,
    kem::consts::U992,
    KOPIS768_L,
    KOPIS768_MU,
    KOPIS768_T
);

variant_impl!(
    kopis1024,
    Kopis1024,
    "Kopis-1024 is designed to have security close to that of AES-256",
    KOPIS1024_CIPHERTEXT_LEN,
    KOPIS1024_PUBKEY_LEN,
    hybrid_array::sizes::U1472,
    hybrid_array::sizes::U1312,
    KOPIS1024_L,
    KOPIS1024_MU,
    KOPIS1024_T
);
