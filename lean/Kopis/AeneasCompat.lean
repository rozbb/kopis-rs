import Aeneas

/-! Lemmas the proofs used from older Aeneas versions, restated against the current library. -/

namespace Aeneas.Std.WP

/-- A successful spec means the computation returns a value satisfying the postcondition. -/
theorem spec_imp_exists {α : Type _} {m : Result α} {P : Post α} (h : spec m P) :
    ∃ y, m = Result.ok y ∧ P y := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, (spec_ok r).1 h⟩
  | vis e k => exact ((spec_vis e k).1 h).elim
  | div => exact (spec_div.1 h).elim

/-- The converse of `spec_imp_exists`. -/
theorem exists_imp_spec {α : Type _} {m : Result α} {P : Post α} (h : ∃ y, m = Result.ok y ∧ P y) :
    spec m P := by
  obtain ⟨y, rfl, hy⟩ := h
  exact (spec_ok y).2 hy

end Aeneas.Std.WP
