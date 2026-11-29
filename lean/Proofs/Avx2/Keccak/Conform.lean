/-
  # Proofs/Avx2/Keccak/Conform.lean — joining `xof4` to `turboSHAKE`.

  Two statements are already proved and completely independent of each other:

  * `Xof4.lean`  — lane `l` of `xof4`'s output is `squeezeByte (absorbed …) RATE`;
  * `Proofs/TurboSHAKE.lean`'s `turboSHAKE_oneBlock_getElem` — byte `i` of `turboSHAKE` is
    `(KP_bytes^[i / rate + 1] st)[i % rate]`.

  This file shows the two right-hand sides are the same function, which needs three things: the
  states agree (`absorbed_eq`), the permutations agree (`sqState_KP`, from `KPBridge.lean`), and
  the byte readouts agree (`wordByte_leWordB`).  Nothing here touches the extraction.
-/
import Proofs.Avx2.Keccak.KPBridge
import Proofs.Avx2.Keccak.Xof4

open Aeneas Aeneas.Std
open Kopis.Avx2
open Result
open RustKopisAvx2

namespace Kopis.Avx2.Keccak

set_option maxHeartbeats 4000000

noncomputable section

/-- Squeezing `n` times on the word view is iterating `KP_bytes` `n` times on the byte view. -/
theorem sqState_KP (st : Bytes 200) (n : ℕ) :
    sqState (fun x y => leWordB st (8 * idx x y)) n
      = fun x y => leWordB (TurboSHAKE.KP_bytes^[n] st) (8 * idx x y) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sqState_succ, ih]
    funext x y
    rw [Function.iterate_succ_apply', leWordB_KP_bytes]

/-- Byte `k` of the word view is byte `k` of the byte view. -/
theorem wordByte_leWordB (st : Bytes 200) (k : ℕ) (hk : k < 200) :
    wordByte (fun x y => leWordB st (8 * idx x y)) k = st[k]! := by
  rw [wordByte, idx_coord (k / 8) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  rw [getLsbD_laneOf]
  simp only [hm, decide_true, Bool.true_and]
  rw [getLsbD_leWordB _ _ _ (by omega),
    show 8 * (k / 8) + (8 * (k % 8) + m) / 8 = k from by omega,
    show (8 * (k % 8) + m) % 8 = m from by omega]

/-- **The squeeze streams agree.**  `keccak.rs`'s output byte and `turboSHAKE`'s output byte are
the same function of the start state — the register side read as words, the spec side as bytes. -/
theorem squeezeByte_eq (st : Bytes 200) (RATE k : ℕ) (hR : 0 < RATE) (hR200 : RATE ≤ 200) :
    squeezeByte (fun x y => leWordB st (8 * idx x y)) RATE k
      = (TurboSHAKE.KP_bytes^[k / RATE + 1] st)[k % RATE]! := by
  rw [squeezeByte, sqState_KP,
    wordByte_leWordB _ _ (by have := Nat.mod_lt k hR; omega)]

theorem getLsbD_leWordOf (f : ℕ → Std.U8) (off z : ℕ) (hz : z < 64) :
    (leWordOf f off).getLsbD z = ((f (off + z / 8)).bv).getLsbD (z % 8) := by
  rw [BitVec.getLsbD_eq_getElem hz, leWordOf, BitVec.getElem_ofFn]

/-- **The absorbed states agree.**  The register array after absorbing the padded block is the
spec's start state, read as words. -/
theorem absorbed_eq (RATE : ℕ) (DS : Std.U8) (pre suf : List Std.U8) (st : Bytes 200)
    (hR200 : RATE ≤ 200) (hfit : 32 + suf.length + 1 < RATE)
    (hst : ∀ j < 200, st[j]! = (padByte RATE DS pre suf j).bv) :
    absorbed RATE DS pre suf = fun x y => leWordB st (8 * idx x y) := by
  funext x y
  have hlt := idx_lt x y
  rw [absorbed]
  by_cases hk : 8 * idx x y < RATE
  · rw [ite_eq_left hk]
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    rw [getLsbD_leWordOf _ _ _ hz, getLsbD_leWordB _ _ _ hz, hst _ (by omega)]
  · rw [ite_eq_right hk]
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    rw [getLsbD_leWordB _ _ _ hz, hst _ (by omega), padByte]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

/-! ## The conformance statement -/

/-- An extracted byte array as a spec byte vector. -/
def bytesOf {n : Std.Usize} (a : Std.Array Std.U8 n) : Bytes (n : ℕ) :=
  Vector.ofFn fun (i : Fin (n : ℕ)) => (a.val[i.val]'(by have := a.property; omega)).bv

theorem getElem!_bytesOf {n : Std.Usize} (a : Std.Array Std.U8 n) (j : ℕ) (hj : j < (n : ℕ)) :
    (bytesOf a)[j]! = (a.val[j]!).bv := by
  rw [getElem!_pos _ j (by simpa using hj), bytesOf, Vector.getElem_ofFn,
    getElem!_pos a.val j (by rw [a.property]; exact hj)]

/-- The message `xof4` hashes in lane `l`: the shared prefix followed by that lane's suffix. -/
def msgOf {S : Std.Usize} (pre : Std.Array Std.U8 32#usize) (suf : Std.Array Std.U8 S) :
    Bytes (32 + S.val) :=
  ((bytesOf pre) ++ (bytesOf suf)).cast (by simp)

theorem getElem!_msgOf {S : Std.Usize} (pre : Std.Array Std.U8 32#usize)
    (suf : Std.Array Std.U8 S) (j : ℕ) (hj : j < 32 + S.val) :
    (msgOf pre suf)[j]!
      = if j < 32 then (pre.val[j]!).bv else (suf.val[j - 32]!).bv := by
  rw [getElem!_pos _ j (by simpa using hj), msgOf]
  simp only [Vector.getElem_cast, Vector.getElem_append]
  by_cases h : j < 32
  · rw [dite_eq_left (by simpa using h), ite_eq_left h, ← getElem!_pos _ j (by simpa using h),
      getElem!_bytesOf pre j (by simpa using h)]
  · rw [dite_eq_right (by simpa using h), ite_eq_right h,
      ← getElem!_pos (bytesOf suf) _ (show j - ((32#usize : Std.Usize) : ℕ) < _ by simp; omega)]
    exact getElem!_bytesOf suf (j - 32) (by omega)

/-- The padded block as a spec state. -/
def padState (RATE : ℕ) (DS : Std.U8) (pre suf : List Std.U8) : Bytes 200 :=
  Vector.ofFn fun (j : Fin 200) => (padByte RATE DS pre suf j.val).bv

theorem getElem!_padState (RATE : ℕ) (DS : Std.U8) (pre suf : List Std.U8) (j : ℕ)
    (hj : j < 200) : (padState RATE DS pre suf)[j]! = (padByte RATE DS pre suf j).bv := by
  rw [getElem!_pos _ j hj, padState, Vector.getElem_ofFn]

/-- **`keccak::xof4` implements TurboSHAKE, four messages at a time.**  Lane `l` of the output is
`turboSHAKE RATE (prefix ‖ suffix_l) DS N`, byte for byte. -/
theorem xof4_turboSHAKE (RATE : Std.Usize) (DS : Std.U8) {S N : Std.Usize}
    (prefix1 : Std.Array Std.U8 32#usize)
    (suffixes : Std.Array (Std.Array Std.U8 S) 4#usize)
    (out : Std.Array (Std.Array Std.U8 N) 4#usize)
    (l : ℕ) (hl : l < 4)
    (hR : RATE.val = 168 ∨ RATE.val = 136)
    (hDS1 : 1 ≤ DS.val) (hDS2 : DS.val ≤ 127)
    (hS : 32 + S.val + 1 < RATE.val)
    (hNmax : N.val + 232 ≤ Std.Usize.max) :
    backend.avx2.keccak.xof4 RATE DS prefix1 suffixes out
      ⦃ (o : Std.Array (Std.Array Std.U8 N) 4#usize) => ∀ j < N.val,
          ((o.val[l]!).val[j]!).bv
            = (TurboSHAKE.turboSHAKE RATE.val (msgOf prefix1 (suffixes.val[l]!)) DS.bv
                N.val ⟨by omega, by omega⟩)[j]! ⦄ := by
  apply WP.spec_mono (xof4_spec RATE DS prefix1 suffixes out l hl hR hDS1 hDS2 hS hNmax)
  intro o ho j hj
  have hsuflen : ((suffixes.val[l]!).val : List Std.U8).length = S.val :=
    (suffixes.val[l]!).property
  have hpad : ∀ k < 200,
      (padState RATE.val DS prefix1.val (suffixes.val[l]!).val)[k]!
        = (padByte RATE.val DS prefix1.val (suffixes.val[l]!).val k).bv :=
    fun k hk => getElem!_padState _ _ _ _ k hk
  rw [ho j hj,
    absorbed_eq RATE.val DS prefix1.val (suffixes.val[l]!).val _ (by omega)
      (by rw [hsuflen]; omega) hpad,
    squeezeByte_eq _ RATE.val j (by omega) (by omega),
    ← TurboSHAKE.turboSHAKE_oneBlock_getElem RATE.val (msgOf prefix1 (suffixes.val[l]!))
      DS.bv N.val ⟨by omega, by omega⟩ (by omega)
      (by simp only [UScalar.bv_toNat]; omega) _ ?_ j hj]
  intro k hk
  rw [hpad k hk, padByte, hsuflen]
  by_cases h1 : k < 32
  · rw [ite_eq_left h1, ite_eq_left (by omega), getElem!_msgOf _ _ k (by omega), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : k < 32 + S.val
    · rw [ite_eq_left h2, ite_eq_left h2, getElem!_msgOf _ _ k (by omega), ite_eq_right h1]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : k = 32 + S.val
      · rw [ite_eq_left h3, ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_right h3]
        by_cases h4 : k = RATE.val - 1
        · rw [ite_eq_left h4, ite_eq_left h4]; rfl
        · rw [ite_eq_right h4, ite_eq_right h4]; rfl

end
end Kopis.Avx2.Keccak
