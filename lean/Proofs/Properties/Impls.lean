import Proofs.Properties.KemDecap
import Proofs.Properties.PkeFromBytes
import Proofs.Equiv
open Aeneas Aeneas.Std Result RustKopisSerial
open Kopis.TurboSHAKE (turboSHAKE256)
open Kopis (DOMSEP_PKHASH)
namespace Kopis.Properties
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- An array's bytes in the spec's byte type. Same body as `TopLevel*.arrayToBytes`. -/
def arrayToSpecBytes {n : Usize} (a : Array U8 n) : 𝔹 (n : ℕ) :=
  Vector.ofFn fun (i : Fin (n : ℕ)) => UInt8.ofBitVec (a.val[i.val]'(by have := a.property; grind)).bv

theorem arrayToSpecBytes_eq {n : Usize} (a : Array U8 n) :
    arrayToSpecBytes a = Bytes.toU8 (arrayToBytes a) := by
  apply Vector.ext; intro i hi; simp [arrayToSpecBytes, arrayToBytes, Bytes.toU8]

/-! ## Concrete public-API wrappers (`impls::kopis512/768/1024`)

Each wrapper fixes `(L, MU, T)` for its parameter set and calls the generic
`kem.encap_deterministic` / `kem.decap`.  These theorems discharge every numeric
side-condition (`ℓ`/`μ`/`t`, the `MU`/`T` ranges, `hfit`, `hbuf`, buffer lengths) by
computation, leaving only the public-key/secret-key ↔ `ExpandSecretKey` correspondences
(to be supplied by a key-generation correctness proof). -/

/-- **Kopis-512 `encapsulate_deterministic` matches `KemEncap`.** -/
theorem kopis512_encapsulate_deterministic_spec
    (self : kem.KemPublicKey 2#usize) (randomness : Array U8 32#usize)
    (pk_bytes : Bytes (Kopis.Explicit.pkSize .Kopis_512))
    -- the coefficient matrices the stored NTT-domain public key denotes
    (V : Mat 2#usize 1#usize) (Amat : Mat 2#usize 2#usize)
    (hpkvecfwd : self.pke_pk.vec_ntt = nttFwdU V)
    (hpkmatfwd : self.pke_pk.mat_a_ntt = nttFwdU Amat)
    (hpkvec : toVecN 10 V
      = Kopis.Explicit.deserialize_vec 10
          (Wychelean.slice pk_bytes 0 (32 * 10 * Kopis.Explicit.ℓ .Kopis_512) (by simp [Kopis.Explicit.pkSize])))
    (hpkvecbnd : UniformBounded V)
    (hpkmat : toMatrix13 Amat
      = Kopis.Explicit.GenMat (Kopis.Explicit.ℓ .Kopis_512)
          (Wychelean.slice pk_bytes (32 * 10 * Kopis.Explicit.ℓ .Kopis_512) 32 (by simp [Kopis.Explicit.pkSize])))
    (hpkmatbnd : UniformBounded Amat)
    (hpkh : arrayToBytes self.hash_pke_pk = turboSHAKE256 pk_bytes DOMSEP_PKHASH.toBitVec 32) :
    impls.kopis512.KemPublicKey2.encapsulate_deterministic_inner self randomness
      ⦃ (r : Array U8 736#usize × kem.SharedSecret) =>
          arrayToBytes r.1
            = (Kopis.Explicit.KemEncap .Kopis_512 ((arrayToBytes randomness).cast rfl) pk_bytes).2
          ∧ arrayToBytes r.2
            = (Kopis.Explicit.KemEncap .Kopis_512 ((arrayToBytes randomness).cast rfl) pk_bytes).1 ⦄ := by
  unfold impls.kopis512.KemPublicKey2.encapsulate_deterministic_inner
  let* ⟨s, back, hs_val, hback⟩ ← Array.to_slice_mut_spec
  have hlenout : s.length = Kopis.Explicit.ctSize .Kopis_512 := by
    rw [Slice.length, hs_val]
    show (Array.repeat 736#usize 0#u8).val.length = 736
    simp
  let* ⟨ss, s1, hss, h1, hct⟩ ← encap_deterministic_spec 10#usize 3#usize randomness self s
    .Kopis_512 pk_bytes rfl rfl rfl (by decide) (by decide) (by scalar_tac) hlenout V Amat
    hpkvecfwd hpkmatfwd hpkvec hpkvecbnd hpkmat hpkmatbnd hpkh
  refine ⟨?_, hss⟩
  have hbridge : arrayToBytes (Array.from_slice (Array.repeat 736#usize 0#u8) s1)
      = sliceToBytes s1 (Kopis.Explicit.ctSize .Kopis_512) h1 := by
    apply Vector.toList_inj.mp
    rw [arrayToBytes_toList, Array.from_slice_val _ s1 (by rw [← Slice.length]; exact h1)]
    exact (sliceToBytes_toList h1).symm
  rw [hback, hbridge, hct]

/-- **Kopis-512 `decapsulate` matches `KemDecap`.** -/
theorem kopis512_decapsulate_spec
    (self : kem.KemSecretKey 2#usize) (encapsulated_key : Array U8 736#usize)
    (sk_seed : Bytes 32) (pk_bytes : Bytes (Kopis.Explicit.pkSize .Kopis_512))
    (S : Mat 2#usize 1#usize) (hskfwd : self.pke_sk = nttFwdS S)
    (hsk : toVector13 S = (Kopis.Explicit.ExpandSecretKey .Kopis_512 sk_seed).1)
    (hskbnd : SecretBounded S (((10 : ℕ) / 2 : ℕ) : ℤ))
    (hz : arrayToBytes self.z = (Kopis.Explicit.ExpandSecretKey .Kopis_512 sk_seed).2.1)
    (hpk : pk_bytes = (Kopis.Explicit.ExpandSecretKey .Kopis_512 sk_seed).2.2.1)
    -- the coefficient matrices the stored NTT-domain public key denotes
    (V : Mat 2#usize 1#usize) (Amat : Mat 2#usize 2#usize)
    (hpkvecfwd : self.kem_pk.pke_pk.vec_ntt = nttFwdU V)
    (hpkmatfwd : self.kem_pk.pke_pk.mat_a_ntt = nttFwdU Amat)
    (hpkvec : toVecN 10 V
      = Kopis.Explicit.deserialize_vec 10
          (Wychelean.slice pk_bytes 0 (32 * 10 * Kopis.Explicit.ℓ .Kopis_512) (by simp [Kopis.Explicit.pkSize])))
    (hpkvecbnd : UniformBounded V)
    (hpkmat : toMatrix13 Amat
      = Kopis.Explicit.GenMat (Kopis.Explicit.ℓ .Kopis_512)
          (Wychelean.slice pk_bytes (32 * 10 * Kopis.Explicit.ℓ .Kopis_512) 32 (by simp [Kopis.Explicit.pkSize])))
    (hpkmatbnd : UniformBounded Amat)
    (hpkh : arrayToBytes self.kem_pk.hash_pke_pk = turboSHAKE256 pk_bytes DOMSEP_PKHASH.toBitVec 32) :
    impls.kopis512.KemSecretKey2.decapsulate self encapsulated_key
      ⦃ (r : kem.SharedSecret) =>
          arrayToBytes r
            = Kopis.Explicit.KemDecap .Kopis_512 sk_seed ((arrayToBytes encapsulated_key).cast rfl) ⦄ := by
  unfold impls.kopis512.KemSecretKey2.decapsulate
  rw [show (lift (Array.to_slice encapsulated_key) : Result (Slice U8))
      = ok (Array.to_slice encapsulated_key) from rfl, bind_ok]
  have hlenct : (Array.to_slice encapsulated_key).length = Kopis.Explicit.ctSize .Kopis_512 := by
    rw [Slice.length, Array.val_to_slice]
    show encapsulated_key.val.length = 736
    simp
  let* ⟨a, ha⟩ ← decap_spec 10#usize 3#usize self (Array.to_slice encapsulated_key)
    .Kopis_512 sk_seed pk_bytes rfl rfl rfl (by decide) (by decide) (by scalar_tac) (by decide)
    hlenct S V Amat hskfwd hpkvecfwd hpkmatfwd hsk hskbnd hz hpk hpkvec hpkvecbnd hpkmat
    hpkmatbnd hpkh
  rw [ha]
  refine congrArg _ (Vector.toList_inj.mp ?_)
  rw [sliceToBytes_toList, Vector.toList_cast, arrayToBytes_toList, Array.val_to_slice]

/-- **Kopis-768 `encapsulate_deterministic` matches `KemEncap`.** -/
theorem kopis768_encapsulate_deterministic_spec
    (self : kem.KemPublicKey 3#usize) (randomness : Array U8 32#usize)
    (pk_bytes : Bytes (Kopis.Explicit.pkSize .Kopis_768))
    -- the coefficient matrices the stored NTT-domain public key denotes
    (V : Mat 3#usize 1#usize) (Amat : Mat 3#usize 3#usize)
    (hpkvecfwd : self.pke_pk.vec_ntt = nttFwdU V)
    (hpkmatfwd : self.pke_pk.mat_a_ntt = nttFwdU Amat)
    (hpkvec : toVecN 10 V
      = Kopis.Explicit.deserialize_vec 10
          (Wychelean.slice pk_bytes 0 (32 * 10 * Kopis.Explicit.ℓ .Kopis_768) (by simp [Kopis.Explicit.pkSize])))
    (hpkvecbnd : UniformBounded V)
    (hpkmat : toMatrix13 Amat
      = Kopis.Explicit.GenMat (Kopis.Explicit.ℓ .Kopis_768)
          (Wychelean.slice pk_bytes (32 * 10 * Kopis.Explicit.ℓ .Kopis_768) 32 (by simp [Kopis.Explicit.pkSize])))
    (hpkmatbnd : UniformBounded Amat)
    (hpkh : arrayToBytes self.hash_pke_pk = turboSHAKE256 pk_bytes DOMSEP_PKHASH.toBitVec 32) :
    impls.kopis768.KemPublicKey3.encapsulate_deterministic_inner self randomness
      ⦃ (r : Array U8 1088#usize × kem.SharedSecret) =>
          arrayToBytes r.1
            = (Kopis.Explicit.KemEncap .Kopis_768 ((arrayToBytes randomness).cast rfl) pk_bytes).2
          ∧ arrayToBytes r.2
            = (Kopis.Explicit.KemEncap .Kopis_768 ((arrayToBytes randomness).cast rfl) pk_bytes).1 ⦄ := by
  unfold impls.kopis768.KemPublicKey3.encapsulate_deterministic_inner
  let* ⟨s, back, hs_val, hback⟩ ← Array.to_slice_mut_spec
  have hlenout : s.length = Kopis.Explicit.ctSize .Kopis_768 := by
    rw [Slice.length, hs_val]
    show (Array.repeat 1088#usize 0#u8).val.length = 1088
    simp
  let* ⟨ss, s1, hss, h1, hct⟩ ← encap_deterministic_spec 8#usize 4#usize randomness self s
    .Kopis_768 pk_bytes rfl rfl rfl (by decide) (by decide) (by scalar_tac) hlenout V Amat
    hpkvecfwd hpkmatfwd hpkvec hpkvecbnd hpkmat hpkmatbnd hpkh
  refine ⟨?_, hss⟩
  have hbridge : arrayToBytes (Array.from_slice (Array.repeat 1088#usize 0#u8) s1)
      = sliceToBytes s1 (Kopis.Explicit.ctSize .Kopis_768) h1 := by
    apply Vector.toList_inj.mp
    rw [arrayToBytes_toList, Array.from_slice_val _ s1 (by rw [← Slice.length]; exact h1)]
    exact (sliceToBytes_toList h1).symm
  rw [hback, hbridge, hct]

/-- **Kopis-768 `decapsulate` matches `KemDecap`.** -/
theorem kopis768_decapsulate_spec
    (self : kem.KemSecretKey 3#usize) (encapsulated_key : Array U8 1088#usize)
    (sk_seed : Bytes 32) (pk_bytes : Bytes (Kopis.Explicit.pkSize .Kopis_768))
    (S : Mat 3#usize 1#usize) (hskfwd : self.pke_sk = nttFwdS S)
    (hsk : toVector13 S = (Kopis.Explicit.ExpandSecretKey .Kopis_768 sk_seed).1)
    (hskbnd : SecretBounded S (((8 : ℕ) / 2 : ℕ) : ℤ))
    (hz : arrayToBytes self.z = (Kopis.Explicit.ExpandSecretKey .Kopis_768 sk_seed).2.1)
    (hpk : pk_bytes = (Kopis.Explicit.ExpandSecretKey .Kopis_768 sk_seed).2.2.1)
    -- the coefficient matrices the stored NTT-domain public key denotes
    (V : Mat 3#usize 1#usize) (Amat : Mat 3#usize 3#usize)
    (hpkvecfwd : self.kem_pk.pke_pk.vec_ntt = nttFwdU V)
    (hpkmatfwd : self.kem_pk.pke_pk.mat_a_ntt = nttFwdU Amat)
    (hpkvec : toVecN 10 V
      = Kopis.Explicit.deserialize_vec 10
          (Wychelean.slice pk_bytes 0 (32 * 10 * Kopis.Explicit.ℓ .Kopis_768) (by simp [Kopis.Explicit.pkSize])))
    (hpkvecbnd : UniformBounded V)
    (hpkmat : toMatrix13 Amat
      = Kopis.Explicit.GenMat (Kopis.Explicit.ℓ .Kopis_768)
          (Wychelean.slice pk_bytes (32 * 10 * Kopis.Explicit.ℓ .Kopis_768) 32 (by simp [Kopis.Explicit.pkSize])))
    (hpkmatbnd : UniformBounded Amat)
    (hpkh : arrayToBytes self.kem_pk.hash_pke_pk = turboSHAKE256 pk_bytes DOMSEP_PKHASH.toBitVec 32) :
    impls.kopis768.KemSecretKey3.decapsulate self encapsulated_key
      ⦃ (r : kem.SharedSecret) =>
          arrayToBytes r
            = Kopis.Explicit.KemDecap .Kopis_768 sk_seed ((arrayToBytes encapsulated_key).cast rfl) ⦄ := by
  unfold impls.kopis768.KemSecretKey3.decapsulate
  rw [show (lift (Array.to_slice encapsulated_key) : Result (Slice U8))
      = ok (Array.to_slice encapsulated_key) from rfl, bind_ok]
  have hlenct : (Array.to_slice encapsulated_key).length = Kopis.Explicit.ctSize .Kopis_768 := by
    rw [Slice.length, Array.val_to_slice]
    show encapsulated_key.val.length = 1088
    simp
  let* ⟨a, ha⟩ ← decap_spec 8#usize 4#usize self (Array.to_slice encapsulated_key)
    .Kopis_768 sk_seed pk_bytes rfl rfl rfl (by decide) (by decide) (by scalar_tac) (by decide)
    hlenct S V Amat hskfwd hpkvecfwd hpkmatfwd hsk hskbnd hz hpk hpkvec hpkvecbnd hpkmat
    hpkmatbnd hpkh
  rw [ha]
  refine congrArg _ (Vector.toList_inj.mp ?_)
  rw [sliceToBytes_toList, Vector.toList_cast, arrayToBytes_toList, Array.val_to_slice]

/-- **Kopis-1024 `encapsulate_deterministic` matches `KemEncap`.** -/
theorem kopis1024_encapsulate_deterministic_spec
    (self : kem.KemPublicKey 4#usize) (randomness : Array U8 32#usize)
    (pk_bytes : Bytes (Kopis.Explicit.pkSize .Kopis_1024))
    -- the coefficient matrices the stored NTT-domain public key denotes
    (V : Mat 4#usize 1#usize) (Amat : Mat 4#usize 4#usize)
    (hpkvecfwd : self.pke_pk.vec_ntt = nttFwdU V)
    (hpkmatfwd : self.pke_pk.mat_a_ntt = nttFwdU Amat)
    (hpkvec : toVecN 10 V
      = Kopis.Explicit.deserialize_vec 10
          (Wychelean.slice pk_bytes 0 (32 * 10 * Kopis.Explicit.ℓ .Kopis_1024) (by simp [Kopis.Explicit.pkSize])))
    (hpkvecbnd : UniformBounded V)
    (hpkmat : toMatrix13 Amat
      = Kopis.Explicit.GenMat (Kopis.Explicit.ℓ .Kopis_1024)
          (Wychelean.slice pk_bytes (32 * 10 * Kopis.Explicit.ℓ .Kopis_1024) 32 (by simp [Kopis.Explicit.pkSize])))
    (hpkmatbnd : UniformBounded Amat)
    (hpkh : arrayToBytes self.hash_pke_pk = turboSHAKE256 pk_bytes DOMSEP_PKHASH.toBitVec 32) :
    impls.kopis1024.KemPublicKey4.encapsulate_deterministic_inner self randomness
      ⦃ (r : Array U8 1472#usize × kem.SharedSecret) =>
          arrayToBytes r.1
            = (Kopis.Explicit.KemEncap .Kopis_1024 ((arrayToBytes randomness).cast rfl) pk_bytes).2
          ∧ arrayToBytes r.2
            = (Kopis.Explicit.KemEncap .Kopis_1024 ((arrayToBytes randomness).cast rfl) pk_bytes).1 ⦄ := by
  unfold impls.kopis1024.KemPublicKey4.encapsulate_deterministic_inner
  let* ⟨s, back, hs_val, hback⟩ ← Array.to_slice_mut_spec
  have hlenout : s.length = Kopis.Explicit.ctSize .Kopis_1024 := by
    rw [Slice.length, hs_val]
    show (Array.repeat 1472#usize 0#u8).val.length = 1472
    simp
  let* ⟨ss, s1, hss, h1, hct⟩ ← encap_deterministic_spec 6#usize 6#usize randomness self s
    .Kopis_1024 pk_bytes rfl rfl rfl (by decide) (by decide) (by scalar_tac) hlenout V Amat
    hpkvecfwd hpkmatfwd hpkvec hpkvecbnd hpkmat hpkmatbnd hpkh
  refine ⟨?_, hss⟩
  have hbridge : arrayToBytes (Array.from_slice (Array.repeat 1472#usize 0#u8) s1)
      = sliceToBytes s1 (Kopis.Explicit.ctSize .Kopis_1024) h1 := by
    apply Vector.toList_inj.mp
    rw [arrayToBytes_toList, Array.from_slice_val _ s1 (by rw [← Slice.length]; exact h1)]
    exact (sliceToBytes_toList h1).symm
  rw [hback, hbridge, hct]

/-- **Kopis-1024 `decapsulate` matches `KemDecap`.** -/
theorem kopis1024_decapsulate_spec
    (self : kem.KemSecretKey 4#usize) (encapsulated_key : Array U8 1472#usize)
    (sk_seed : Bytes 32) (pk_bytes : Bytes (Kopis.Explicit.pkSize .Kopis_1024))
    (S : Mat 4#usize 1#usize) (hskfwd : self.pke_sk = nttFwdS S)
    (hsk : toVector13 S = (Kopis.Explicit.ExpandSecretKey .Kopis_1024 sk_seed).1)
    (hskbnd : SecretBounded S (((6 : ℕ) / 2 : ℕ) : ℤ))
    (hz : arrayToBytes self.z = (Kopis.Explicit.ExpandSecretKey .Kopis_1024 sk_seed).2.1)
    (hpk : pk_bytes = (Kopis.Explicit.ExpandSecretKey .Kopis_1024 sk_seed).2.2.1)
    -- the coefficient matrices the stored NTT-domain public key denotes
    (V : Mat 4#usize 1#usize) (Amat : Mat 4#usize 4#usize)
    (hpkvecfwd : self.kem_pk.pke_pk.vec_ntt = nttFwdU V)
    (hpkmatfwd : self.kem_pk.pke_pk.mat_a_ntt = nttFwdU Amat)
    (hpkvec : toVecN 10 V
      = Kopis.Explicit.deserialize_vec 10
          (Wychelean.slice pk_bytes 0 (32 * 10 * Kopis.Explicit.ℓ .Kopis_1024) (by simp [Kopis.Explicit.pkSize])))
    (hpkvecbnd : UniformBounded V)
    (hpkmat : toMatrix13 Amat
      = Kopis.Explicit.GenMat (Kopis.Explicit.ℓ .Kopis_1024)
          (Wychelean.slice pk_bytes (32 * 10 * Kopis.Explicit.ℓ .Kopis_1024) 32 (by simp [Kopis.Explicit.pkSize])))
    (hpkmatbnd : UniformBounded Amat)
    (hpkh : arrayToBytes self.kem_pk.hash_pke_pk = turboSHAKE256 pk_bytes DOMSEP_PKHASH.toBitVec 32) :
    impls.kopis1024.KemSecretKey4.decapsulate self encapsulated_key
      ⦃ (r : kem.SharedSecret) =>
          arrayToBytes r
            = Kopis.Explicit.KemDecap .Kopis_1024 sk_seed ((arrayToBytes encapsulated_key).cast rfl) ⦄ := by
  unfold impls.kopis1024.KemSecretKey4.decapsulate
  rw [show (lift (Array.to_slice encapsulated_key) : Result (Slice U8))
      = ok (Array.to_slice encapsulated_key) from rfl, bind_ok]
  have hlenct : (Array.to_slice encapsulated_key).length = Kopis.Explicit.ctSize .Kopis_1024 := by
    rw [Slice.length, Array.val_to_slice]
    show encapsulated_key.val.length = 1472
    simp
  let* ⟨a, ha⟩ ← decap_spec 6#usize 6#usize self (Array.to_slice encapsulated_key)
    .Kopis_1024 sk_seed pk_bytes rfl rfl rfl (by decide) (by decide) (by scalar_tac) (by decide)
    hlenct S V Amat hskfwd hpkvecfwd hpkmatfwd hsk hskbnd hz hpk hpkvec hpkvecbnd hpkmat
    hpkmatbnd hpkh
  rw [ha]
  refine congrArg _ (Vector.toList_inj.mp ?_)
  rw [sliceToBytes_toList, Vector.toList_cast, arrayToBytes_toList, Array.val_to_slice]


/-! ## `KemPublicKey::to_bytes`

The public serialization entry point: unlike `PkePublicKey::serialize` it allocates its own
buffer, so the specs below take no length hypothesis. -/

/-- **Kopis-512 `KemPublicKey::to_bytes` writes the vector rows then the matrix seed.** -/
theorem kopis512_to_bytes_spec (self : kem.KemPublicKey 2#usize) :
    impls.kopis512.KemPublicKey2.to_bytes self
      ⦃ (r : Array U8 672#usize) =>
          (arrayToBytes r).toList
            = (vecBytesFlat self.pke_pk).toList
              ++ (arrayToBytes self.pke_pk.matrix_seed).toList ⦄ := by
  unfold impls.kopis512.KemPublicKey2.to_bytes kem.KemPublicKey.serialize
  let* ⟨s, back, hs_val, hback⟩ ← Array.to_slice_mut_spec
  have hlenout : s.val.length = (2#usize).val * 320 + 32 := by
    rw [hs_val]; show (Array.repeat 672#usize 0#u8).val.length = _; simp
  let* ⟨s1, h1, hbytes⟩ ← pke_serialize_spec self.pke_pk s hlenout (by scalar_tac)
  rw [hback, arrayToBytes_toList,
    Array.from_slice_val _ s1 (by rw [← Slice.length, h1]; rfl)]
  exact hbytes

/-- **Kopis-768 `KemPublicKey::to_bytes` writes the vector rows then the matrix seed.** -/
theorem kopis768_to_bytes_spec (self : kem.KemPublicKey 3#usize) :
    impls.kopis768.KemPublicKey3.to_bytes self
      ⦃ (r : Array U8 992#usize) =>
          (arrayToBytes r).toList
            = (vecBytesFlat self.pke_pk).toList
              ++ (arrayToBytes self.pke_pk.matrix_seed).toList ⦄ := by
  unfold impls.kopis768.KemPublicKey3.to_bytes kem.KemPublicKey.serialize
  let* ⟨s, back, hs_val, hback⟩ ← Array.to_slice_mut_spec
  have hlenout : s.val.length = (3#usize).val * 320 + 32 := by
    rw [hs_val]; show (Array.repeat 992#usize 0#u8).val.length = _; simp
  let* ⟨s1, h1, hbytes⟩ ← pke_serialize_spec self.pke_pk s hlenout (by scalar_tac)
  rw [hback, arrayToBytes_toList,
    Array.from_slice_val _ s1 (by rw [← Slice.length, h1]; rfl)]
  exact hbytes

/-- **Kopis-1024 `KemPublicKey::to_bytes` writes the vector rows then the matrix seed.** -/
theorem kopis1024_to_bytes_spec (self : kem.KemPublicKey 4#usize) :
    impls.kopis1024.KemPublicKey4.to_bytes self
      ⦃ (r : Array U8 1312#usize) =>
          (arrayToBytes r).toList
            = (vecBytesFlat self.pke_pk).toList
              ++ (arrayToBytes self.pke_pk.matrix_seed).toList ⦄ := by
  unfold impls.kopis1024.KemPublicKey4.to_bytes kem.KemPublicKey.serialize
  let* ⟨s, back, hs_val, hback⟩ ← Array.to_slice_mut_spec
  have hlenout : s.val.length = (4#usize).val * 320 + 32 := by
    rw [hs_val]; show (Array.repeat 1312#usize 0#u8).val.length = _; simp
  let* ⟨s1, h1, hbytes⟩ ← pke_serialize_spec self.pke_pk s hlenout (by scalar_tac)
  rw [hback, arrayToBytes_toList,
    Array.from_slice_val _ s1 (by rw [← Slice.length, h1]; rfl)]
  exact hbytes


/-- **Kopis-512: parse a received public key and serialize it again through the public entry
points; the bytes are unchanged.**  Both `from_bytes` and `to_bytes` allocate, so unlike the
`PkePublicKey` form there is no buffer-length hypothesis. -/
theorem kopis512_from_bytes_to_bytes_spec (pk_bytes : Array U8 672#usize) :
    (do let kpk ← impls.kopis512.KemPublicKey2.from_bytes pk_bytes
        impls.kopis512.KemPublicKey2.to_bytes kpk)
      ⦃ (r : Array U8 672#usize) => arrayToSpecBytes r = arrayToSpecBytes pk_bytes ⦄ := by
  unfold impls.kopis512.KemPublicKey2.from_bytes
  rw [show (lift pk_bytes.to_slice : Result (Slice U8)) = ok (Array.to_slice pk_bytes) from rfl,
    bind_ok]
  apply WP.spec_bind (from_bytes_inner_bytes_spec (L := 2#usize) (Array.to_slice pk_bytes)
    (by simp only [Slice.length, Array.val_to_slice]; exact pk_bytes.property)
    (by scalar_tac) (by scalar_tac))
  rintro kpk ⟨hparts, -⟩
  apply WP.spec_mono (kopis512_to_bytes_spec kpk)
  rintro r hbytes
  rw [arrayToSpecBytes_eq, arrayToSpecBytes_eq]
  refine congrArg Bytes.toU8 (Vector.toList_inj.mp ?_)
  rw [hbytes, hparts, arrayToBytes_toList, Array.val_to_slice]

/-- **Kopis-768: parse a received public key and serialize it again through the public entry
points; the bytes are unchanged.**  Both `from_bytes` and `to_bytes` allocate, so unlike the
`PkePublicKey` form there is no buffer-length hypothesis. -/
theorem kopis768_from_bytes_to_bytes_spec (pk_bytes : Array U8 992#usize) :
    (do let kpk ← impls.kopis768.KemPublicKey3.from_bytes pk_bytes
        impls.kopis768.KemPublicKey3.to_bytes kpk)
      ⦃ (r : Array U8 992#usize) => arrayToSpecBytes r = arrayToSpecBytes pk_bytes ⦄ := by
  unfold impls.kopis768.KemPublicKey3.from_bytes
  rw [show (lift pk_bytes.to_slice : Result (Slice U8)) = ok (Array.to_slice pk_bytes) from rfl,
    bind_ok]
  apply WP.spec_bind (from_bytes_inner_bytes_spec (L := 3#usize) (Array.to_slice pk_bytes)
    (by simp only [Slice.length, Array.val_to_slice]; exact pk_bytes.property)
    (by scalar_tac) (by scalar_tac))
  rintro kpk ⟨hparts, -⟩
  apply WP.spec_mono (kopis768_to_bytes_spec kpk)
  rintro r hbytes
  rw [arrayToSpecBytes_eq, arrayToSpecBytes_eq]
  refine congrArg Bytes.toU8 (Vector.toList_inj.mp ?_)
  rw [hbytes, hparts, arrayToBytes_toList, Array.val_to_slice]

/-- **Kopis-1024: parse a received public key and serialize it again through the public entry
points; the bytes are unchanged.**  Both `from_bytes` and `to_bytes` allocate, so unlike the
`PkePublicKey` form there is no buffer-length hypothesis. -/
theorem kopis1024_from_bytes_to_bytes_spec (pk_bytes : Array U8 1312#usize) :
    (do let kpk ← impls.kopis1024.KemPublicKey4.from_bytes pk_bytes
        impls.kopis1024.KemPublicKey4.to_bytes kpk)
      ⦃ (r : Array U8 1312#usize) => arrayToSpecBytes r = arrayToSpecBytes pk_bytes ⦄ := by
  unfold impls.kopis1024.KemPublicKey4.from_bytes
  rw [show (lift pk_bytes.to_slice : Result (Slice U8)) = ok (Array.to_slice pk_bytes) from rfl,
    bind_ok]
  apply WP.spec_bind (from_bytes_inner_bytes_spec (L := 4#usize) (Array.to_slice pk_bytes)
    (by simp only [Slice.length, Array.val_to_slice]; exact pk_bytes.property)
    (by scalar_tac) (by scalar_tac))
  rintro kpk ⟨hparts, -⟩
  apply WP.spec_mono (kopis1024_to_bytes_spec kpk)
  rintro r hbytes
  rw [arrayToSpecBytes_eq, arrayToSpecBytes_eq]
  refine congrArg Bytes.toU8 (Vector.toList_inj.mp ?_)
  rw [hbytes, hparts, arrayToBytes_toList, Array.val_to_slice]

end Kopis.Properties
