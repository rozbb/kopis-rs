import Proofs.Properties.RingArith
import Proofs.Properties.GenMatrix
import Proofs.SpecLemmas
import Proofs.Properties.Serialize
open Aeneas Aeneas.Std Result RustKopisSerial
open scoped BigOperators
namespace Kopis.Properties

set_option maxHeartbeats 1000000

/-! ## Popcount — `sample::popcount_{u8,u16}` return the number of set bits (= sum of the bit
values). -/

@[step] theorem U8.popcount_spec (x : U8) :
    sample.popcount_u8 x
      ⦃ (r : U32) => r.val = ∑ i ∈ Finset.range 8, (x.bv.getLsbD i).toNat ⦄ := by
  unfold sample.popcount_u8
  have hx : x.val < 256 := by scalar_tac
  step as ⟨ x1, hx1 ⟩
  have hx1v : x1.val = x.val := by
    rw [hx1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨ i, hi, _ ⟩
  step as ⟨ i1, hi1, _ ⟩
  step as ⟨ i2, hi2, _ ⟩
  have : i.val ≤ 85 := by rw [hi, UScalar.val_and]; exact Nat.and_le_right
  have : i2.val ≤ 85 := by rw [hi2, UScalar.val_and]; exact Nat.and_le_right
  step as ⟨ x2, hx2 ⟩
  step as ⟨ i3, hi3, _ ⟩
  step as ⟨ i4, hi4, _ ⟩
  step as ⟨ i5, hi5, _ ⟩
  have : i3.val ≤ 51 := by rw [hi3, UScalar.val_and]; exact Nat.and_le_right
  have : i5.val ≤ 51 := by rw [hi5, UScalar.val_and]; exact Nat.and_le_right
  step as ⟨ x3, hx3 ⟩
  step as ⟨ i6, hi6, _ ⟩
  step as ⟨ i7, hi7, _ ⟩
  have : i6.val ≤ 15 := by rw [hi6, UScalar.val_and]; exact Nat.and_le_right
  have : i7.val ≤ 255 := by rw [hi7]; have : x3.val ≤ 102 := by omega
                            exact Nat.le_trans (Nat.shiftRight_le _ _) (by omega)
  step as ⟨ r, hr ⟩
  rw [hr, hi6, hi7, UScalar.val_and, hx3, hi3, hi5, UScalar.val_and, UScalar.val_and, hi4, hx2,
    hi, hi2, UScalar.val_and, UScalar.val_and, hi1, hx1v]
  exact popcount8_eq x.val hx

@[step] theorem U16.popcount_spec (x : U16) :
    sample.popcount_u16 x
      ⦃ (r : U32) => r.val = ∑ i ∈ Finset.range 16, (x.bv.getLsbD i).toNat ⦄ := by
  unfold sample.popcount_u16
  step*
  · have h8 : ∀ b : U8, ∑ j ∈ Finset.range 8, (b.bv.getLsbD j).toNat ≤ 8 := fun b =>
      (Finset.sum_le_sum fun j _ => Bool.toNat_le _).trans (by simp)
    have := h8 i; have := h8 i3; scalar_tac
  have hlo : ∀ j < 8, i.bv.getLsbD j = x.bv.getLsbD j := by
    intro j hj
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, UScalar.bv_toNat, UScalar.bv_toNat, i_post,
      UScalar.cast_val_eq, Nat.testBit_mod_two_pow]
    simp [hj]
  have hhi : ∀ j < 8, i3.bv.getLsbD j = x.bv.getLsbD (8 + j) := by
    intro j hj
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, UScalar.bv_toNat, UScalar.bv_toNat, i3_post,
      UScalar.cast_val_eq, Nat.testBit_mod_two_pow, i2_post, Nat.testBit_shiftRight]
    simp [hj]
  rw [r_post, i1_post, i4_post, show Finset.range 16 = Finset.range (8 + 8) from rfl,
    Finset.sum_range_add]
  congr 1 <;> refine Finset.sum_congr rfl fun j hj => ?_ <;> simp only [Finset.mem_range] at hj
  · rw [hlo j hj]
  · rw [hhi j hj]

/-- Popcount of `w` masked to its low `h` bits (`mask = 2^h - 1`) is the sum of
the low `h` bits of `w`. -/
theorem popcount_low_mask (w mask : U16) (h : ℕ) (hh : h ≤ 16)
    (hmask : ∀ i, mask.bv.getLsbD i = decide (i < h)) :
    ∑ i ∈ Finset.range 16, ((w &&& mask).bv.getLsbD i).toNat
      = ∑ i ∈ Finset.range h, (w.bv.getLsbD i).toNat := by
  have hstep : ∀ i, ((w &&& mask).bv.getLsbD i).toNat
      = if i < h then (w.bv.getLsbD i).toNat else 0 := by
    intro i
    rw [show (w &&& mask).bv = w.bv &&& mask.bv from rfl, BitVec.getLsbD_and, hmask i]
    by_cases hi : i < h <;> simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The mask `2^half - 1` has bit `i` set iff `i < half`. -/
theorem mask_getLsbD (mask : U16) (half : ℕ) (hm : mask.val = 2 ^ half - 1) (i : ℕ) :
    mask.bv.getLsbD i = decide (i < half) := by
  have h : mask.bv.getLsbD i = mask.val.testBit i := by rw [UScalar.val, BitVec.getLsbD]
  rw [h, hm, Nat.testBit_two_pow_sub_one]

/-- `u16::wrapping_sub` cast into `ZMod (2¹³)` is the `ZMod` difference (the wrap
`% 2¹⁶` is absorbed since `2¹³ ∣ 2¹⁶`). -/
theorem wrapping_sub_toZMod13 (a b : U16) :
    (((core.num.U16.wrapping_sub a b).val : ℕ) : ZMod (2 ^ 13))
      = (a.val : ZMod (2 ^ 13)) - (b.val : ZMod (2 ^ 13)) := by
  have hsize : UScalar.size .U16 = 2 ^ 16 := by rw [UScalar.size_def]; rfl
  have hy : b.val ≤ 2 ^ 16 := by have := U16.lt_succ_max b; omega
  have h216 : ((2 ^ 16 : ℕ) : ZMod (2 ^ 13)) = 0 := by
    rw [show (2 : ℕ) ^ 16 = 2 ^ 13 * 8 from by norm_num, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have castMod : ∀ x : ℕ, ((x % 2 ^ 16 : ℕ) : ZMod (2 ^ 13)) = (x : ZMod (2 ^ 13)) := fun x => by
    conv_rhs => rw [← Nat.mod_add_div x (2 ^ 16)]
    push_cast; ring
  rw [core.num.U16.wrapping_sub_val_eq, hsize, castMod, Nat.cast_add, Nat.cast_sub hy, h216]
  ring

end Kopis.Properties
