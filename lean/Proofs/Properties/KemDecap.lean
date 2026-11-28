import Proofs.Properties.KemEncap
import Proofs.Properties.PkeDecryptTop
import Proofs.Properties.Hash
import Proofs.Properties.SubtleModel
open Aeneas Aeneas.Std Result RustKopisSerial
open scoped Wychelean.Notations
open Kopis.TurboSHAKE (turboSHAKE256)
open Kopis (DOMSEP_FO DOMSEP_PKHASH DOMSEP_NOREJECT)
namespace Kopis.Properties
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

/-- `6#u8` bit-vector is the implicit-rejection domain separator. -/
theorem domsep_noreject_bv : (6#u8).bv = DOMSEP_NOREJECT.toBitVec := by decide

/-- Byte-concat bridge for the reject hash: an array `A` followed by a slice `b`. -/
theorem turboSHAKE256_array_slice_concat (A : Array U8 32#usize) (b : Slice U8)
    (D : Byte) (N n : ℕ) (hb : b.length = n) :
    turboSHAKE256 (u8ListToBytes (A.val ++ b.val)) D N
      = turboSHAKE256 (arrayToBytes A ‖ sliceToBytes b n hb) D N := by
  refine turboSHAKE256_congr _ _ _ _ ?_
  have e1 : (u8ListToBytes (A.val ++ b.val)).toList = (A.val ++ b.val).map (·.bv) := by
    simp only [u8ListToBytes, Vector.toList_ofFn]; rw [List.ofFn_getElem_eq_map]
  rw [e1, bappend_toList, arrayToBytes_toList, sliceToBytes_toList, List.map_append]

/-- **Rust `kem.decap` matches the spec `KemDecap`.** -/
theorem decap_spec {L : Usize} (MU T : Usize) (sk : kem.KemSecretKey L)
    (ciphertext : Slice U8) (p : Kopis.Explicit.ParameterSet) (sk_seed : Bytes 32)
    (pk_bytes : Bytes (Kopis.Explicit.pkSize p))
    (hℓ : Kopis.Explicit.ℓ p = L.val) (hμ : Kopis.Explicit.μ p = MU.val) (ht : Kopis.Explicit.t p = T.val)
    (hMU : MU.val = 6 ∨ MU.val = 8 ∨ MU.val = 10) (hT : 3 ≤ T.val ∧ T.val ≤ 6)
    (hfit : L.val * 10 * 256 ≤ Usize.max) (hbuf : Kopis.Explicit.ctSize p ≤ 1472)
    (hlenct : ciphertext.length = Kopis.Explicit.ctSize p)
    -- the coefficient data the stored NTT-domain key material denotes
    (S : Mat L 1#usize) (V : Mat L 1#usize) (Amat : Mat L L)
    (hskfwd : sk.pke_sk = nttFwdS S)
    (hpkvecfwd : sk.kem_pk.pke_pk.vec_ntt = nttFwdU V)
    (hpkmatfwd : sk.kem_pk.pke_pk.mat_a_ntt = nttFwdU Amat)
    (hsk : toVector13 S = hℓ ▸ (Kopis.Explicit.ExpandSecretKey p sk_seed).1)
    (hskbnd : SecretBounded S ((MU.val / 2 : ℕ) : ℤ))
    (hz : arrayToBytes sk.z = (Kopis.Explicit.ExpandSecretKey p sk_seed).2.1)
    (hpk : pk_bytes = (Kopis.Explicit.ExpandSecretKey p sk_seed).2.2.1)
    (hpkvec : toVecN 10 V
      = hℓ ▸ Kopis.Explicit.deserialize_vec 10
          (Wychelean.slice pk_bytes 0 (32 * 10 * Kopis.Explicit.ℓ p) (by simp [Kopis.Explicit.pkSize])))
    (hpkvecbnd : UniformBounded V)
    (hpkmat : toMatrix13 Amat
      = hℓ ▸ Kopis.Explicit.GenMat (Kopis.Explicit.ℓ p)
          (Wychelean.slice pk_bytes (32 * 10 * Kopis.Explicit.ℓ p) 32 (by simp [Kopis.Explicit.pkSize])))
    (hpkmatbnd : UniformBounded Amat)
    (hpkh : arrayToBytes sk.kem_pk.hash_pke_pk = turboSHAKE256 pk_bytes DOMSEP_PKHASH.toBitVec 32) :
    kem.decap MU T sk ciphertext
      ⦃ (r : Array U8 32#usize) =>
          arrayToBytes r
            = Kopis.Explicit.KemDecap p sk_seed (sliceToBytes ciphertext (Kopis.Explicit.ctSize p) hlenct) ⦄ := by
  unfold kem.decap
  have hct : Kopis.Explicit.ctSize p = L.val * 320 + T.val * 32 := by
    simp only [Kopis.Explicit.ctSize, hℓ, ht]; ring
  simp only [pke.ciphertext_len]
  let* ⟨n0, hn0⟩ ← Std.Usize.mul_spec (x := 256#usize) (y := L) (by scalar_tac)
  let* ⟨n1, hn1⟩ ← Std.Usize.mul_spec (x := n0) (y := 10#usize) (by rw [hn0]; scalar_tac)
  let* ⟨n2, hn2⟩ ← Std.Usize.div_spec
  let* ⟨n3, hn3⟩ ← Std.Usize.mul_spec (x := 256#usize) (y := T) (by scalar_tac)
  let* ⟨n4, hn4⟩ ← Std.Usize.div_spec
  let* ⟨right_val, hrv⟩ ← Std.Usize.add_spec (x := n2) (y := n4)
    (by rw [hn2, hn1, hn0, hn4, hn3]; rw [hct] at hlenct; scalar_tac)
  have hrvv : right_val.val = Kopis.Explicit.ctSize p := by
    rw [hrv, hn2, hn1, hn0, hn4, hn3, hct]; omega
  rw [show massert (ciphertext.len = right_val) = ok () from by
    have hlv : ciphertext.len = right_val :=
      UScalar.eq_of_val_eq (by rw [Slice.len_val, hrvv]; exact hlenct)
    simp only [massert, ite_eq_left hlv], bind_ok]
  -- PkeDecrypt
  have hfitex : fitsExactly L.val ((MU.val / 2 : ℕ) : ℤ) := by
    have h := fitsExactly_paramSet p; rw [hℓ, hμ] at h; exact h
  let* ⟨randomness, hrand⟩ ← decrypt_spec T sk.pke_sk ciphertext p sk_seed ((MU.val / 2 : ℕ) : ℤ)
    hℓ ht hT hfit hfitex S hskfwd hskbnd
    (by rcases hMU with h | h | h <;> rw [h] <;> norm_num) hlenct hsk
  let* ⟨ randomness_z, hrandomness_z ⟩ ← zeroizing_new_spec
  -- FO XOF: k / rprime windows from the 64-byte squeeze
  step*
  rw [hrandomness_z] at a3_post; subst a3
  have habs : hasherAbsorbed hasher2 = randomness.val ++ sk.kem_pk.hash_pke_pk.val := by
    rw [hasher2_post, hasher1_post, hasher_post, s_post, s1_post]; simp [Array.to_slice, Slice.from_val]
  have hrm0 : readerModel xof = (5#u8, randomness.val ++ sk.kem_pk.hash_pke_pk.val) := by
    rw [xof_post, habs]
  have hrm1 : readerModel xof1 = (5#u8, randomness.val ++ sk.kem_pk.hash_pke_pk.val) := by
    rw [xof1_post3, hrm0]
  have hs2len : s2.length = 32 := by
    rw [Slice.length, s2_post]; simp
  have hs4len : s4.length = 32 := by
    rw [Slice.length, s4_post]; simp
  have hoff1 : readerOffset xof1 = 32 := by rw [xof1_post2, xof_post1, hs2len]
  set b := turboSHAKE256 (arrayToBytes randomness ‖ arrayToBytes sk.kem_pk.hash_pke_pk) DOMSEP_FO.toBitVec 64 with hb
  have hkbytes : s3.val.map (·.bv) = (Wychelean.slice b 0 32 (by omega)).toList := by
    rw [xof1_post1, hrm0, xof_post1, hs2len]
    dsimp only [WP.spec_ok]
    simp only [domsep_fo_bv]
    rw [turboSHAKE256_two_array_concat, turboSHAKE256_read_window_gen _ _ 0 64 (by omega)]
  have hrbytes : s5.val.map (·.bv) = (Wychelean.slice b 32 32 (by omega)).toList := by
    rw [__post1, hrm1, hoff1, hs4len]
    dsimp only [WP.spec_ok]
    simp only [domsep_fo_bv]
    rw [turboSHAKE256_two_array_concat, turboSHAKE256_read_window_gen _ _ 32 64 (by omega)]
  have e32 : ((32#usize : Usize).val : ℕ) = 32 := rfl
  have hs3len : s3.length = 32 := by rw [xof1_post, hs2len]
  have hs5len : s5.length = 32 := by rw [__post, hs4len]
  have hk1val : (to_slice_mut_back s3).val = s3.val := by
    rw [to_slice_mut_back_post]; exact Array.from_slice_val _ s3 (by rw [← Slice.length, hs3len]; exact e32.symm)
  have hr1val : (to_slice_mut_back1 s5).val = s5.val := by
    rw [to_slice_mut_back1_post]; exact Array.from_slice_val _ s5 (by rw [← Slice.length, hs5len]; exact e32.symm)
  have hk1bytes : arrayToBytes (to_slice_mut_back s3) = Wychelean.slice b 0 32 (by omega) := by
    apply Vector.toList_inj.mp; rw [arrayToBytes_toList, hk1val]; exact hkbytes
  have hr1bytes : arrayToBytes (to_slice_mut_back1 s5) = Wychelean.slice b 32 32 (by omega) := by
    apply Vector.toList_inj.mp; rw [arrayToBytes_toList, hr1val]; exact hrbytes
  -- reconstructed ciphertext buffer (handled by step*)
  have hrclen : cprime.length = Kopis.Explicit.ctSize p := by
    rw [cprime_post1, hrvv]
  rw [a5_post1] at a9_post; subst a9
  -- re-encrypt with (msg = randomness, coins = rprime)
  let* ⟨cprime1, hrc1len, hrc1eq⟩ ← encrypt_deterministic_spec MU T sk.kem_pk.pke_pk randomness
    (to_slice_mut_back1 s5) cprime p hℓ hμ ht hMU ⟨by omega, by omega⟩ hfit hrclen
    pk_bytes V Amat hpkvecfwd hpkmatfwd hpkvec hpkvecbnd hpkmat hpkmatbnd
  -- reject hash  turboSHAKE256 (z ‖ c) DOMSEP_NOREJECT.toBitVec 32
  rw [show (lift (Array.to_slice sk.z) : Result (Slice U8)) = ok (Array.to_slice sk.z) from rfl,
    bind_ok]
  let* ⟨reject_val, hreject⟩ ← turboshake256_hash_spec 6#u8 (Array.to_slice sk.z) ciphertext
  let* ⟨ reject_z, hreject_z ⟩ ← zeroizing_new_spec
  -- constant-time compare + select
  let* ⟨matched, hmatched⟩ ← ct_eq_slice_u8_spec cprime1 ciphertext
  let* ⟨ a11, ha11 ⟩ ← zeroizing_deref_spec
  rw [hreject_z] at ha11; subst a11
  let* ⟨ a13, ha13 ⟩ ← zeroizing_deref_spec
  rw [a4_post1] at ha13; subst a13
  let* ⟨out, hout⟩ ← conditional_select_array_u8_spec reject_val (to_slice_mut_back s3) matched
  -- === final assembly ===
  -- structural fact: `pkh` component is the hash of the `pk` component
  have hpkh_rel : (Kopis.Explicit.ExpandSecretKey p sk_seed).2.2.2
      = turboSHAKE256 (Kopis.Explicit.ExpandSecretKey p sk_seed).2.2.1 DOMSEP_PKHASH.toBitVec 32 := by
    simp only [Kopis.Explicit.ExpandSecretKey]
  have hpkh2 : (Kopis.Explicit.ExpandSecretKey p sk_seed).2.2.2 = arrayToBytes sk.kem_pk.hash_pke_pk := by
    rw [hpkh_rel, ← hpk, ← hpkh]
  -- `b` matches the spec's `turboSHAKE256 (randomness ‖ pkh)` (bridged at the list level to
  -- avoid the `Bytes 32` vs `Bytes ↑32#usize` size-index mismatch)
  have hbspec : b = turboSHAKE256
      (Kopis.Explicit.PkeDecrypt p sk_seed (sliceToBytes ciphertext (Kopis.Explicit.ctSize p) hlenct)
        ‖ (Kopis.Explicit.ExpandSecretKey p sk_seed).2.2.2) DOMSEP_FO.toBitVec 64 := by
    rw [hb]
    refine turboSHAKE256_congr _ _ _ _ ?_
    rw [bappend_toList, bappend_toList, congrArg Vector.toList hrand]
    exact congrArg (Vector.toList _ ++ ·) (congrArg Vector.toList hpkh2.symm)
  -- `cprime = sliceToBytes cprime1`
  have hcprime : Kopis.Explicit.PkeEncrypt p (Wychelean.slice b 32 32 (by omega)) pk_bytes
        (arrayToBytes randomness)
      = sliceToBytes cprime1 (Kopis.Explicit.ctSize p) hrc1len := by
    rw [← hr1bytes]; exact hrc1eq.symm
  -- transform the Rust result into an `ite` over a `Prop`
  rw [hout, hmatched, apply_ite (f := fun a => arrayToBytes a), hk1bytes, hreject]
  simp only [decide_eq_true_eq]
  -- reduce the spec side, then match branch-by-branch
  simp only [Kopis.Explicit.KemDecap]
  refine if_congr ?_ ?_ ?_
  · -- condition
    rw [← hbspec, ← hpk, ← hrand, hcprime,
      sliceToBytes_inj ciphertext cprime1 (Kopis.Explicit.ctSize p) hlenct hrc1len]
    exact eq_comm
  · -- accept branch:  slice b 0 32
    rw [← hbspec]
  · -- reject branch
    rw [Array.val_to_slice,
      turboSHAKE256_array_slice_concat sk.z ciphertext (6#u8).bv 32 (Kopis.Explicit.ctSize p) hlenct,
      domsep_noreject_bv, hz]

end Kopis.Properties
