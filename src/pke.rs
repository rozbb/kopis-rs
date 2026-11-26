//! This file implements the IND-CPA-secure Kopis PKE scheme

use crate::{
    arithmetic::{Matrix, NttMatrix, RingElem},
    consts::{DOMSEP_KGEXPAND, DOMSEP_PKHASH, MAX_L, MAX_T, RING_DEG},
    sample::{gen_matrix_from_seed, gen_secret_from_seed},
    ser::deserialize_generic,
};

use turboshake::CTurboShake256;
use turboshake::digest::{ExtendableOutput, Update, XofReader};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

/// The serialized length of one public-vector ring element: an element of `R10`, packed
/// at `10` bits per coefficient, i.e. 320 bytes.
const PK_VEC_ELEM_BYTES: usize = 256 * 10 / 8;

/// A secret key for the Kopis PKE scheme (expanded form, NTT domain).
#[derive(Zeroize, ZeroizeOnDrop)]
pub(crate) struct PkeSecretKey<const L: usize>(NttMatrix<L, 1>);

/// A public key for the Kopis PKE scheme
#[derive(Clone)]
pub struct PkePublicKey<const L: usize> {
    /// The seed used to generate `mat_a` and thus `mat_a_ntt`
    matrix_seed: [u8; 32],
    /// The expanded public matrix `mat_a`, in NTT form. Precomputed here so that repeated encryptions
    /// (e.g. every encapsulation and every FO re-encryption during decapsulation) don't have to
    /// re-run the XOF that derives it from `matrix_seed`, nor re-transform it.
    mat_a_ntt: NttMatrix<L, L>,
    /// The public vector in NTT form, precomputed for the inner product in every encryption.
    vec_ntt: NttMatrix<L, 1>,
    /// The serialized public vector. Stored here so that `vec_ntt` doesn't have to be
    /// repeatedly converted on `Self::serialize`
    vec_bytes: [[u8; PK_VEC_ELEM_BYTES]; L],
}

// The NTT-domain fields aren't canonical, so compare only the serialized-form fields
impl<const L: usize> PartialEq for PkePublicKey<L> {
    fn eq(&self, other: &Self) -> bool {
        self.matrix_seed == other.matrix_seed && self.vec_bytes == other.vec_bytes
    }
}

impl<const L: usize> Eq for PkePublicKey<L> {}

impl<const L: usize> PkePublicKey<L> {
    pub const SERIALIZED_LEN: usize = 256 * L * 10 / 8 + 32;

    /// Serializes this public key to a byte string. `out_buf` MUST have length
    /// `Self::SERIALIZED_LEN`
    // Explicit index loop (not `.iter().enumerate()`) to stay friendly to the aeneas extractor.
    #[allow(clippy::needless_range_loop)]
    pub(crate) fn serialize(&self, out_buf: &mut [u8]) {
        assert_eq!(out_buf.len(), Self::SERIALIZED_LEN);

        // The stored bytes are already the serialization: the L packed vector chunks, then the
        // seed. Copy each chunk into place, then the seed as the 32-byte tail.
        for i in 0..L {
            let start = i * PK_VEC_ELEM_BYTES;
            out_buf[start..start + PK_VEC_ELEM_BYTES].copy_from_slice(&self.vec_bytes[i]);
        }
        out_buf[L * PK_VEC_ELEM_BYTES..].copy_from_slice(&self.matrix_seed);
    }

    // `needless_range_loop`: explicit index loop kept for aeneas-extraction friendliness.
    #[allow(clippy::unwrap_used, clippy::needless_range_loop)]
    pub(crate) fn from_bytes(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), Self::SERIALIZED_LEN);

        let (vec_slice, seed) = bytes.split_at(Self::SERIALIZED_LEN - 32);
        let matrix_seed: [u8; 32] = seed.try_into().unwrap(); // checked above

        // Deserialize the vector transiently, only to build its NTT form; the structured vector
        // itself is not kept.
        let vec = Matrix::deserialize_10(vec_slice);
        let vec_ntt = NttMatrix::from_uniform_matrix(&vec);

        // Store the vector's packed bytes verbatim (10-bit packing is canonical, so this is
        // exactly what `serialize` would re-emit).
        let mut vec_bytes = [[0u8; PK_VEC_ELEM_BYTES]; L];
        for i in 0..L {
            let start = i * PK_VEC_ELEM_BYTES;
            vec_bytes[i].copy_from_slice(&vec_slice[start..start + PK_VEC_ELEM_BYTES]);
        }

        let mat_a = gen_matrix_from_seed::<L>(&matrix_seed);
        let mat_a_ntt = NttMatrix::from_uniform_matrix(&mat_a);
        Self {
            matrix_seed,
            mat_a_ntt,
            vec_bytes,
            vec_ntt,
        }
    }

    /// Returns the public key hash
    // From the spec:
    // let pkh = TurboSHAKE256(pk, 32, DOMSEP_PKHASH)
    //
    // `needless_range_loop`: explicit index loop kept for aeneas-extraction friendliness, as in
    // `serialize` above. The parts cannot be passed to `turboshake256_hash` instead, because
    // there are `L + 1` of them and a `&[&[u8]]` is a nested borrow, which aeneas rejects.
    #[allow(clippy::needless_range_loop)]
    pub(crate) fn hash(&self) -> [u8; 32] {
        let mut hasher = CTurboShake256::<DOMSEP_PKHASH>::default();
        for i in 0..L {
            hasher.update(&self.vec_bytes[i]);
        }
        hasher.update(&self.matrix_seed);

        let mut out = [0u8; 32];
        let mut reader = hasher.finalize_xof();
        reader.read(&mut out);
        out
    }
}

/// The maximum length of a ciphertext (PKE or KEM, since they're the same), for all parameter
/// choices, for a message that is 32-bytes.
pub const fn max_ciphertext_len() -> usize {
    256 * MAX_L * 10 / 8 + 256 * MAX_T / 8
}

/// The length of a ciphertext (PKE or KEM, since they're the same) for a given parameter choice,
/// for a message that is 32-bytes
pub const fn ciphertext_len<const L: usize, const T: usize>() -> usize {
    256 * L * 10 / 8 + 256 * T / 8
}

/// Expands a 32-byte secret key into the full decapsulation key components.
///
/// Returns (vec_s, z, pk, pkh) where:
/// - `vec_s` is the secret vector
/// - `z` is 32 bytes used for rejection in decapsulation
/// - `pk` is the public key
/// - `pkh` is the hash of the public key
// From the spec:
// fn ExpandSecretKey(
//   sk: [u8; 32]
// ) -> (VecR13, [u8; 32], [u8; PK_SIZE], [u8; 32]):
//   let randomness = TurboSHAKE256(sk || (ℓ as u8), 96, DOMSEP_KGEXPAND)
//   let mat_seed = randomness[..32]
//   let secret_seed = randomness[32..64]
//   let z = randomness[64..]
//
//   let mat_A = GenMat(mat_seed)
//   let vec_s = GenSecret(secret_seed)
//   let vec_b = CompressToR10(transpose(mat_A) * vec_s)
//   let pk = serialize_vec(10, vec_b) || mat_seed
//   let pkh = TurboSHAKE256(pk, 32, DOMSEP_PKHASH)
//
//   return (vec_s, z, pk, pkh)
//
// `needless_range_loop`: explicit index loop kept for aeneas-extraction friendliness.
#[allow(clippy::needless_range_loop)]
pub(crate) fn expand_secret_key<const L: usize, const MU: usize>(
    sk: &[u8; 32],
) -> (PkeSecretKey<L>, [u8; 32], PkePublicKey<L>, [u8; 32]) {
    let mut mat_seed = [0u8; 32];
    let mut secret_seed = Zeroizing::new([0u8; 32]);
    let mut z = [0u8; 32];

    let mut xof = {
        let mut hasher = CTurboShake256::<DOMSEP_KGEXPAND>::default();
        hasher.update(sk);
        hasher.update(&[L as u8]);
        hasher.finalize_xof()
    };
    xof.read(&mut mat_seed);
    xof.read(&mut *secret_seed);
    xof.read(&mut z);

    let mat_a = gen_matrix_from_seed::<L>(&mat_seed);
    let vec_s = Zeroizing::new(gen_secret_from_seed::<L, MU>(&secret_seed));
    let mat_a_ntt = NttMatrix::from_uniform_matrix(&mat_a);
    let vec_s_ntt = NttMatrix::from_secret_matrix(&vec_s);
    let vec_b = compress_to_r10(mat_a_ntt.mul_transpose(&vec_s_ntt));

    // vec_b was shifted by 3, so each coeff is < 2^13, as required by from_uniform_matrix
    let vec_b_ntt = NttMatrix::from_uniform_matrix(&vec_b);

    // Pack vec_b into its serialized bytes; we keep those, not the structured vector.
    let mut vec_b_bytes = [[0u8; PK_VEC_ELEM_BYTES]; L];
    for i in 0..L {
        vec_b.0[i][0].serialize::<10>(&mut vec_b_bytes[i]);
    }

    let pk = PkePublicKey {
        matrix_seed: mat_seed,
        mat_a_ntt,
        vec_bytes: vec_b_bytes,
        vec_ntt: vec_b_ntt,
    };
    let pkh = pk.hash();

    (PkeSecretKey(vec_s_ntt), z, pk, pkh)
}

/// Decrypts a ciphertext using the given secret key. `ct` MUST have length
/// `ciphertext_len::<L, T>()`.
// From the spec:
// fn PkeDecrypt(sk: [u8; 32], ct: [u8; CT_SIZE]) -> [u8; 32]:
//   let (vec_s, ...) = ExpandSecretKey(sk)
//   let vec_bprime = deserialize_vec(10, ct[..256*ℓ*10/8])
//   let cm = deserialize_elem(t, ct[256*ℓ*10/8..])
//   let v = transpose(vec_bprime) * (vec_s as VecR10)
//   let cm10 = (cm as R10) << (10 - t)
//   let mprime = DecodeMsg(v - cm10)
//   return serialize_elem(1, mprime)
pub(crate) fn decrypt<const L: usize, const T: usize>(sk: &PkeSecretKey<L>, ct: &[u8]) -> [u8; 32] {
    assert_eq!(ct.len(), ciphertext_len::<L, T>());
    let (bprime_bytes, cm_bytes) = ct.split_at(256 * L * 10 / 8);

    let vec_s_ntt = &sk.0;
    let vec_bprime: Matrix<L, 1> = Matrix::deserialize_10(bprime_bytes);
    let mut cm = RingElem::deserialize::<T>(cm_bytes);
    let vec_bprime_ntt = NttMatrix::from_uniform_matrix(&vec_bprime);
    let v: Zeroizing<RingElem> = Zeroizing::new(vec_bprime_ntt.mul_transpose(vec_s_ntt).into());

    cm.shift_left(10 - T);
    let cm10 = cm;

    let mprime = Zeroizing::new(decode_msg::<T>(&*v - &cm10));
    let mut m = [0u8; 32];
    mprime.serialize::<1>(&mut m);
    m
}

/// Encrypts a message with a given public key and randomness. `out_buf` MUST have length
/// `ciphertext_len::<L, T>()`.
// From the spec:
// fn PkeEncrypt(
//   randomness: [u8; 32],
//   pk: [u8; PK_SIZE],
//   msg: [u8; 32]
// ) -> [u8; CT_SIZE]:
//   let vec_b = deserialize_vec(10, pk[..256*ℓ*10/8])
//   let mat_seed = pk[256*ℓ*10/8..]
//   let m = deserialize_elem(1, msg)
//
//   let mat_A = GenMat(mat_seed)
//   let vec_sprime = GenSecret(randomness)
//   let vec_bprime = CompressToR10(mat_A * vec_sprime)
//   let vprime = transpose(vec_b) * (vec_sprime as VecR10)
//   let cm = CompressToRt(vprime - ((m as R10) << 9))
//
//   let ct = serialize_vec(10, vec_bprime) || serialize_elem(t, cm)
//   return ct
pub(crate) fn encrypt_deterministic<const L: usize, const MU: usize, const T: usize>(
    randomness: &[u8; 32],
    pk: &PkePublicKey<L>,
    msg: &[u8; 32],
    out_buf: &mut [u8],
) {
    assert_eq!(out_buf.len(), ciphertext_len::<L, T>());

    // pk caches vec_b and mat_A, in NTT form
    let vec_b_ntt = &pk.vec_ntt;
    let mat_a_ntt = &pk.mat_a_ntt;
    let mut m = Zeroizing::new(RingElem(deserialize_generic::<RING_DEG, 1>(msg)));

    let vec_sprime = Zeroizing::new(gen_secret_from_seed::<L, MU>(randomness));
    let vec_sprime_ntt = Zeroizing::new(NttMatrix::from_secret_matrix(&vec_sprime));
    let vec_bprime = compress_to_r10(mat_a_ntt.mul(&vec_sprime_ntt));
    let vprime: RingElem = vec_b_ntt.mul_transpose(&vec_sprime_ntt).into();

    m.shift_left(9);
    let cm = compress_to_rt::<T>(&vprime - &*m);

    let (bprime_buf, cm_buf) = out_buf.split_at_mut(256 * L * 10 / 8);
    vec_bprime.serialize::<10>(bprime_buf);
    cm.serialize::<T>(cm_buf);
}

// From the spec:
// fn CompressToR10(v: VecR13) -> VecR10:
//   let h1 = make_r13([4u13; 256])
//   let h = make_vec13([h1; ℓ])
//   let s = (v + h) >> 3
//   return (s as VecR10)
fn compress_to_r10<const L: usize>(mut v: Matrix<L, 1>) -> Matrix<L, 1> {
    v.wrapping_add_to_all(4);
    v.shift_right(3);
    v
}

// From the spec:
// fn CompressToRt(r: R10) -> Rt:
//   let h1 = make_r10([4u10; 256])
//   let s = (r + h1) >> (10 - t)
//   return (s as Rt)
fn compress_to_rt<const T: usize>(mut r: RingElem) -> RingElem {
    r.wrapping_add_to_all(4);
    r.shift_right(10 - T);
    r
}

// From the spec:
// fn DecodeMsg(r: R10) -> R1:
//   let h2 = make_r10([2^8 - 2^(10-t-1) + 4; 256])
//   let s = (r + h2) >> 9
//   return (s as R1)
fn decode_msg<const T: usize>(mut r: RingElem) -> RingElem {
    let h2 = (1 << 8) - (1 << (10 - T - 1)) + 4;
    r.wrapping_add_to_all(h2);
    r.shift_right(9);
    r
}

#[cfg(test)]
mod test {
    use super::*;
    use crate::consts::*;

    use rand::RngCore;

    // Tests that Decrypt(Encrypt(m)) == m
    #[test]
    fn encryption_correctness() {
        test_enc_dec::<KOPIS512_L, KOPIS512_T, KOPIS512_MU>();
        test_enc_dec::<KOPIS768_L, KOPIS768_T, KOPIS768_MU>();
        test_enc_dec::<KOPIS1024_L, KOPIS1024_T, KOPIS1024_MU>();
    }

    // Helper function that encrypts and decrypts a random 32-byte message
    fn test_enc_dec<const L: usize, const T: usize, const MU: usize>() {
        let mut rng = rand::rng();
        let mut backing_buf = [0u8; max_ciphertext_len()];

        for _ in 0..100 {
            // Generate a random secret key seed and expand it
            let mut sk_seed = [0u8; 32];
            rng.fill_bytes(&mut sk_seed);
            let (sk, _, pk, _) = expand_secret_key::<L, MU>(&sk_seed);

            // Encrypt a random message
            let mut enc_seed = [0u8; 32];
            let mut msg = [0u8; 32];
            rng.fill_bytes(&mut enc_seed);
            rng.fill_bytes(&mut msg);
            let ct_buf = &mut backing_buf[..ciphertext_len::<L, T>()];
            encrypt_deterministic::<L, MU, T>(&enc_seed, &pk, &msg, ct_buf);

            // Decrypt and check equality
            let recovered_msg = decrypt::<L, T>(&sk, ct_buf);
            assert_eq!(msg, recovered_msg);
        }
    }
}
