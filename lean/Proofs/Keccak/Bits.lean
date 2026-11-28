/-
  # Proofs/Keccak/Bits.lean — index helpers for the 25-word Keccak state.

  `keccak.rs` stores lane `(x, y)` at `state[5 * y + x]`, the flat index FIPS 202 §3.1.2 uses for
  the 1600-bit string.  This file fixes that index, and the `getElem!` reader for `List.set` the
  register proofs use.
-/
import Proofs.Bits.Lanes

namespace Kopis.Keccak
set_option maxHeartbeats 1000000

/-! ## A `getElem!` reader for `List.set`

Used wherever a proof has to read back an array the extracted code has just written at a literal
index.  Lean has `List.getElem_set_self` / `List.getElem_set_of_ne` but no `getElem!` form, and
the `getElem!` form is what avoids a dependent rewrite on the index. -/

theorem getElem!_list_set {α : Type _} [Inhabited α] (l : List α) (j : ℕ)
    (v : α) (k : ℕ) (hj : j < l.length) :
    (l.set j v)[k]! = if k = j then v else l[k]! := by
  by_cases h : k = j
  · subst h
    rw [getElem!_pos _ k (by rw [List.length_set]; exact hj), List.getElem_set_self, ite_eq_left rfl]
  · by_cases hk : k < l.length
    · rw [getElem!_pos _ k (by rw [List.length_set]; exact hk),
        List.getElem_set_of_ne (Ne.symm h), ← getElem!_pos _ k hk, ite_eq_right h]
    · rw [getElem!_neg _ k (by rw [List.length_set]; exact hk), getElem!_neg _ k hk, ite_eq_right h]

/-! ## The state as 25 words

`A[x][y]` is the lane at word index `5y + x`, which is the index `keccak.rs` stores it at
(`state[5 * y + x]`) and the index FIPS 202 §3.1.2 places it at in the 1600-bit string. -/

/-- The flat word index FIPS 202 §3.1.2 and `keccak.rs` both use. -/
@[reducible] def idx (x y : Fin 5) : Nat := 5 * y.val + x.val

theorem idx_lt (x y : Fin 5) : idx x y < 25 := by
  have := x.isLt; have := y.isLt; simp only [idx]; omega

/-- The coordinates a flat word index came from. -/
def coordX (k : ℕ) : Fin 5 := ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩

def coordY (k : ℕ) : Fin 5 := ⟨k / 5 % 5, Nat.mod_lt _ (by norm_num)⟩

theorem idx_coord (k : ℕ) (h : k < 25) : idx (coordX k) (coordY k) = k := by
  simp only [idx, coordX, coordY]; omega
end Kopis.Keccak
