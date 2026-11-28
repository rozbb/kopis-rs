import Proofs.Properties.RingArith
import Proofs.Properties.Serialize
open Aeneas Aeneas.Std Result RustKopisSerial
open scoped BigOperators
namespace Kopis.Properties

open arithmetic.plain_arith (RingElem)

/-! # Modulus bridge: `Poly.coerce` (2¹⁶ → 2¹⁰) is a ring homomorphism.

The Rust pipeline computes `mul_transpose` at the physical modulus `2¹⁶`, but the spec
`matVecMul` works at `2¹⁰`.  These lemmas let us push the `2¹⁶ → 2¹⁰` reduction through
`+` and `*`, matching the two computations. -/

/-- The coefficient reduction `x ↦ x.val` is exactly the ring hom `ZMod.castHom`. -/
theorem castHom_eq_val10 (x : ZMod (2 ^ 16)) :
    (ZMod.castHom (show (2 ^ 10 : ℕ) ∣ 2 ^ 16 by norm_num) (ZMod (2 ^ 10))) x
      = (x.val : ZMod (2 ^ 10)) := by
  rw [ZMod.castHom_apply, ZMod.natCast_val]

theorem coerce_getElem10 (a : Kopis.Poly (2 ^ 16)) (i : ℕ) (hi : i < 256) :
    (Kopis.Poly.coerce a (2 ^ 10))[i]'hi = ((a[i]'hi).val : ZMod (2 ^ 10)) := by
  simp only [Kopis.Poly.coerce, Vector.getElem_map]

theorem coerce_getElem!10 (a : Kopis.Poly (2 ^ 16)) (i : ℕ) (hi : i < 256) :
    (Kopis.Poly.coerce a (2 ^ 10))[i]! = ((a[i]!).val : ZMod (2 ^ 10)) := by
  rw [getElem!_pos _ i hi, getElem!_pos a i hi, coerce_getElem10]

/-- `coerce` distributes over polynomial addition. -/
theorem coerce_add10 (a b : Kopis.Poly (2 ^ 16)) :
    Kopis.Poly.coerce (a + b) (2 ^ 10)
      = Kopis.Poly.coerce a (2 ^ 10) + Kopis.Poly.coerce b (2 ^ 10) := by
  apply Vector.ext; intro p hp
  rw [coerce_getElem10 _ p hp,
    show (Kopis.Poly.coerce a (2 ^ 10) + Kopis.Poly.coerce b (2 ^ 10))
        = Kopis.Poly.add (Kopis.Poly.coerce a (2 ^ 10))
            (Kopis.Poly.coerce b (2 ^ 10)) from rfl,
    show (a + b) = Kopis.Poly.add a b from rfl]
  simp only [Kopis.Poly.add, Vector.getElem_zipWith]
  rw [← castHom_eq_val10, map_add, castHom_eq_val10, castHom_eq_val10, coerce_getElem10 a p hp,
    coerce_getElem10 b p hp]

set_option maxHeartbeats 1000000 in
/-- `coerce` distributes over the negacyclic polynomial product. -/
theorem coerce_mul10 (a b : Kopis.Poly (2 ^ 16)) :
    Kopis.Poly.coerce (a * b) (2 ^ 10)
      = Kopis.Poly.coerce a (2 ^ 10) * Kopis.Poly.coerce b (2 ^ 10) := by
  apply Vector.ext; intro p hp
  set f := ZMod.castHom (show (2 ^ 10 : ℕ) ∣ 2 ^ 16 by norm_num) (ZMod (2 ^ 10)) with hf
  rw [coerce_getElem10 _ p hp, show (a * b) = Kopis.Poly.mul a b from rfl, mul_get a b p hp,
    show (Kopis.Poly.coerce a (2 ^ 10) * Kopis.Poly.coerce b (2 ^ 10))
        = Kopis.Poly.mul (Kopis.Poly.coerce a (2 ^ 10))
            (Kopis.Poly.coerce b (2 ^ 10)) from rfl,
    mul_get _ _ p hp, ← castHom_eq_val10]
  simp only [convCoeff, map_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hi256 : i < 256 := Finset.mem_range.mp hi
  have hj256 : j < 256 := Finset.mem_range.mp hj
  have hfa : f (a[i]!) = (Kopis.Poly.coerce a (2 ^ 10))[i]! := by
    rw [castHom_eq_val10, coerce_getElem!10 a i hi256]
  have hfb : f (b[j]!) = (Kopis.Poly.coerce b (2 ^ 10))[j]! := by
    rw [castHom_eq_val10, coerce_getElem!10 b j hj256]
  simp only [convContrib]
  by_cases hij : (i + j) % 256 = p
  · rw [ite_eq_left hij, ite_eq_left hij]
    by_cases hlt : i + j < 256
    · rw [ite_eq_left hlt, ite_eq_left hlt, map_mul, hfa, hfb]
    · rw [ite_eq_right hlt, ite_eq_right hlt, map_neg, map_mul, hfa, hfb]
  · rw [ite_eq_right hij, ite_eq_right hij, map_zero]

/-- `coerce` sends `0` to `0`. -/
theorem coerce_zero10 : Kopis.Poly.coerce (0 : Kopis.Poly (2 ^ 16)) (2 ^ 10)
    = (0 : Kopis.Poly (2 ^ 10)) := by
  apply Vector.ext; intro p hp
  rw [coerce_getElem10 _ p hp]
  show (((Kopis.Poly.zero (2 ^ 16))[p]'hp).val : ZMod (2 ^ 10))
      = (Kopis.Poly.zero (2 ^ 10))[p]'hp
  simp only [Kopis.Poly.zero, Vector.getElem_replicate, ZMod.val_zero, Nat.cast_zero]

/-- `coerce` as a bundled additive homomorphism `Poly 2¹⁶ →+ Poly 2¹⁰`. -/
def coerceHom10 : Kopis.Poly (2 ^ 16) →+ Kopis.Poly (2 ^ 10) where
  toFun r := Kopis.Poly.coerce r (2 ^ 10)
  map_zero' := coerce_zero10
  map_add' := coerce_add10

/-- `coerce` distributes over a finite sum. -/
theorem coerce_sum10 {ι : Type*} (s : Finset ι) (f : ι → Kopis.Poly (2 ^ 16)) :
    Kopis.Poly.coerce (∑ i ∈ s, f i) (2 ^ 10)
      = ∑ i ∈ s, Kopis.Poly.coerce (f i) (2 ^ 10) :=
  map_sum coerceHom10 f s

end Kopis.Properties
