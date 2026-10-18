import Kopis.Properties.CompressRt
import Kopis.Properties.DecodeMsg
import Kopis.Properties.Ntt
open Aeneas Aeneas.Std Result RustKopisSerial
namespace Kopis.Properties

open arithmetic.plain_arith (Matrix RingElem)

set_option maxHeartbeats 1000000

/-! Specs for the small helpers in `pke.rs` that mirror spec functions one-to-one. -/

/-- `Matrix<1, 1>::into()` is the matrix's only entry. -/
theorem ringElem_from_matrix11_spec (m : Matrix 1#usize 1#usize) :
    core.convert.IntoFrom.into arithmetic.plain_arith.RingElem.Insts.CoreConvertFromMatrix11 m
      ⦃ (r : RingElem) => r = (m.val[0]!).val[0]! ⦄ := by
  unfold core.convert.IntoFrom.into arithmetic.plain_arith.RingElem.Insts.CoreConvertFromMatrix11
    arithmetic.plain_arith.RingElem.Insts.CoreConvertFromMatrix11.from
  let* ⟨arow, harow⟩ ← Array.index_usize_spec m 0#usize (by have := m.property; scalar_tac)
  let* ⟨r, hr⟩ ← Array.index_usize_spec arow 0#usize (by have := arow.property; scalar_tac)
  rw [hr, harow,
    getElem!_pos m.val 0 (by have := m.property; simp_all),
    getElem!_pos _ 0 (by have := (m.val[0]!).property; simp_all)]

/-- `compress_to_r10` adds `h₁ = 4` to every coefficient, then shifts right by 3. -/
theorem compress_to_r10_spec {L : Usize} (v : Matrix L 1#usize) :
    pke.compress_to_r10 v
      ⦃ (r : Matrix L 1#usize) => ∃ v1 : Matrix L 1#usize,
          (∀ (i : Nat) (_hi : i < L.val) (j : Nat) (_hj : j < (1#usize : Usize).val),
            toRingElem ((v1.val[i]!).val[j]!) = addC 4#u16 (toRingElem ((v.val[i]!).val[j]!))) ∧
          (∀ (i : Nat) (_hi : i < L.val) (j : Nat) (_hj : j < (1#usize : Usize).val),
            toRingElem ((r.val[i]!).val[j]!)
              = Spec.Kopis.Poly.shiftRight (toRingElem ((v1.val[i]!).val[j]!)) 3) ∧
          UniformBounded r ⦄ := by
  unfold pke.compress_to_r10
  let* ⟨v1, hv1⟩ ← matrix_wrapping_add_to_all_spec v 4#u16
  let* ⟨r, hr, hbnd⟩ ← spec_and (matrix_shift_right_spec v1 3#usize (by scalar_tac))
    (shift_right_uniformBounded v1 3#usize (by scalar_tac))
  exact ⟨v1, hv1, hr, hbnd⟩

/-- `compress_to_rt` is the spec's `CompressToRt`. -/
theorem compress_to_rt_spec (T : Usize) (r : RingElem) (hT : T.val ≤ 10) :
    pke.compress_to_rt T r
      ⦃ (c : RingElem) =>
          toPolyN T.val c = Spec.Kopis.Explicit.CompressToRt T.val ((toRingElem r).coerce (2 ^ 10)) ⦄ := by
  unfold pke.compress_to_rt
  let* ⟨c1, hc1⟩ ← wrapping_add_to_all_spec r 4#u16
  let* ⟨e, he, _⟩ ← Std.Usize.sub_spec (x := 10#usize) (y := T) (by scalar_tac)
  have hev : e.val = 10 - T.val := by scalar_tac
  let* ⟨c2, hc2⟩ ← shift_right_spec c1 e (by scalar_tac)
  apply compressRt_ring_bridge r c1 c2 T.val hT
  · rw [hc1]; congr 1
  · rw [hc2, hev]

/-- `decode_msg` is the spec's `DecodeMsg`. -/
theorem decode_msg_spec (T : Usize) (r : RingElem) (hT : 3 ≤ T.val ∧ T.val ≤ 6) :
    pke.decode_msg T r
      ⦃ (m : RingElem) =>
          toPolyN 1 m = Spec.Kopis.Explicit.DecodeMsg T.val ((toRingElem r).coerce (2 ^ 10)) ⦄ := by
  unfold pke.decode_msg
  -- h2 = 2⁸ - 2⁹⁻ᵀ + 4.  The `2⁸` is a closed term, so evaluate it.
  have e8 : ((1#u16 : U16) <<< (8#i32 : I32) : Result U16) = ok 256#u16 := rfl
  simp only [e8, bind_tc_ok]
  have h256 : (256#u16 : U16).val = 2 ^ 8 := by scalar_tac
  let* ⟨i1, hi1, _⟩ ← Std.Usize.sub_spec (x := 10#usize) (y := T) (by scalar_tac)
  let* ⟨i2, hi2, _⟩ ← Std.Usize.sub_spec (x := i1) (y := 1#usize) (by scalar_tac)
  have hi2v : i2.val = 9 - T.val := by rw [hi2, hi1]; omega
  let* ⟨i3, hi3, _⟩ ← Std.U16.ShiftLeft_spec 1#u16 i2 (by scalar_tac)
  have hi3v : i3.val = 2 ^ (9 - T.val) := by
    rw [hi3, hi2v]; simp only [Nat.shiftLeft_eq, one_mul]
    rw [Nat.mod_eq_of_lt]
    calc 2 ^ (9 - T.val) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ < U16.size := by simp only [U16.size, U16.numBits]; norm_num
  let* ⟨i4, hi4, _⟩ ← Std.U16.sub_spec (x := 256#u16) (y := i3) (by
    rw [hi3v, h256]
    calc 2 ^ (9 - T.val) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ 8 := by norm_num)
  have hi4v : i4.val = 2 ^ 8 - 2 ^ (9 - T.val) := by rw [hi4, hi3v]; norm_num
  have h4v : (4#u16 : U16).val = 4 := by scalar_tac
  let* ⟨h2, hh2⟩ ← Std.U16.add_spec (x := i4) (y := 4#u16) (by
    rw [hi4v, h4v]
    have hb : 2 ^ (9 - T.val) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e8 : (2 : ℕ) ^ 8 = 256 := by norm_num
    have em : U16.max = 65535 := by simp only [U16.max, U16.numBits]; norm_num
    omega)
  have hh2v : h2.val = 2 ^ 8 - 2 ^ (9 - T.val) + 4 := by rw [hh2, hi4v]
  let* ⟨r1, hr1⟩ ← wrapping_add_to_all_spec r h2
  let* ⟨r2, hr2⟩ ← shift_right_spec r1 9#usize (by scalar_tac)
  apply decodeMsg_ring_bridge r r1 r2 T.val ⟨by omega, by omega⟩
  · rw [hr1]; congr 2; rw [hh2v]
  · rw [hr2]

end Kopis.Properties
