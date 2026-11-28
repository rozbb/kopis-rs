import Proofs.Properties.GenMatrix
open Aeneas Aeneas.Std Result RustKopisSerial
open Kopis.TurboSHAKE (turboSHAKE256)
namespace Kopis.Properties
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-- Reusable spec for the generic two-input turboSHAKE256 hash: absorbing `input0`
then `input1` under domain separator `DS` and squeezing 32 bytes yields exactly
`turboSHAKE256` applied to the concatenated inputs. -/
theorem turboshake256_hash_spec (DS : Std.U8) (input0 input1 : Slice U8)
    (hDS : 1 ≤ DS.val ∧ DS.val ≤ 0x7F) :
    turboshake256_hash DS input0 input1
      ⦃ (r : Array U8 32#usize) =>
          arrayToBytes r = turboSHAKE256
            (u8ListToBytes (input0.val ++ input1.val)) DS.bv 32 ⦄ := by
  have e32 : (32#usize).val = 32 := rfl
  unfold turboshake256_hash
  step*
  have habs : hasherAbsorbed hasher2 = input0.val ++ input1.val := by
    rw [hasher2_post, hasher1_post, hasher_post]; simp
  have hslen : s.length = 32 := by
    rw [Slice.length, s_post]; exact (Array.repeat 32#usize 0#u8).property
  have hs1len : s1.length = 32 := by rw [__post, hslen]
  rw [reader_post, reader_post1] at __post1
  dsimp only at __post1
  rw [Nat.zero_add, hslen] at __post1
  rw [habs] at __post1
  rw [to_slice_mut_back_post]
  apply Vector.toList_inj.mp
  rw [arrayToBytes_toList, Array.from_slice_val _ s1 (by rw [← Slice.length, hs1len]; exact e32.symm)]
  exact __post1

end Kopis.Properties
