import AeneasOutput.ExtractedRustSerial
open Aeneas Aeneas.Std Result RustKopisSerial
namespace Kopis.Properties

/-! ## Constant-time primitive model (`subtle` crate trust boundary)

The `subtle` crate's `ConstantTimeEq`/`ConditionallySelectable` are external and
Aeneas-axiomatised as opaque.  We model their *functional* behaviour (ignoring the
constant-time guarantee, which is a side-channel property invisible to the value spec):
`ct_eq a b` yields a `Choice` set exactly when `a = b`, and `conditional_select a b c`
returns `b` when the choice is set, `a` otherwise. -/

/-- The boolean a `subtle.Choice` stands for. -/
opaque choiceModel : subtle.Choice → Bool

/-- `ct_eq` on `U8` slices: the resulting `Choice` is set iff the slices are equal. -/
@[step] axiom ct_eq_slice_u8_spec (a b : Slice U8) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq a b
      ⦃ (c : subtle.Choice) => choiceModel c = decide (a.val = b.val) ⦄

/-- `conditional_select a b c` on `U8` arrays returns `b` if `c` is set, else `a`. -/
@[step] axiom conditional_select_array_u8_spec {N : Usize} (a b : Array U8 N) (ch : subtle.Choice) :
    Array.Insts.SubtleConditionallySelectable.conditional_select
        U8.Insts.SubtleConditionallySelectable a b ch
      ⦃ (r : Array U8 N) => r = if choiceModel ch = true then b else a ⦄

end Kopis.Properties
