/-
  # Proofs/Avx2/Keccak/KPBridge.lean — the spec's permutation is the twelve register rounds.

  `SpecState.lean` says the two *states* are the same object.  This file says the two *maps* on
  them are the same: one `TurboSHAKE.KP_bytes` is twelve `RndW` rounds at round indices
  12 … 23, which is what `Permute.lean` proves `keccak::permute` computes.

  Keccak-p's rounds are a `Fin.foldl` between `vecToState` and `stateToVec`; `RndIter` unrolls
  that fold, and the two conversions are inverse (`vecToState_stateToVec`).
-/
import Proofs.Avx2.Keccak.SpecState

namespace Kopis.Avx2.Keccak

open Kopis.Avx2
open Wychelean Wychelean.Permutations.Keccak

set_option maxHeartbeats 4000000

/-- `n` rounds of `Rnd` from round index `start`: the `State`-level twin of `rounds`. -/
def RndIter (A : State .w1600) (start : ℕ) : ℕ → State .w1600
  | 0 => A
  | n + 1 => RndIter (Rnd A start) (start + 1) n

theorem wordsOf_RndIter (A : State .w1600) (start n : ℕ) :
    wordsOf (RndIter A start n) = rounds (wordsOf A) start n := by
  induction n generalizing A start with
  | zero => rfl
  | succ m ih => rw [RndIter, rounds_succ, ih, wordsOf_Rnd]

theorem foldl_Rnd (A : State .w1600) (start n : ℕ) :
    Fin.foldl n (fun A (j : Fin n) => Rnd A ((start + j.val : ℕ) : Int)) A = RndIter A start n := by
  induction n generalizing A start with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ, RndIter, ← ih (Rnd A start) (start + 1)]
    have h1 : (fun (x : State .w1600) (i : Fin m) => Rnd x ((start + i.succ.val : ℕ) : Int))
        = (fun (x : State .w1600) (i : Fin m) => Rnd x ((start + 1 + i.val : ℕ) : Int)) := by
      funext x i; simp only [Fin.val_succ]; congr 2; omega
    simp only [Fin.val_zero, Nat.add_zero]
    exact congrArg (fun f => Fin.foldl m f (Rnd A start)) h1

/-- **Keccak-p[1600, 12] is twelve rounds at indices 12 … 23**, between the two conversions. -/
theorem KP_eq (S : BitVec 1600) :
    Hashes.TurboSHAKE.Internal.KP S = stateToVec (RndIter (vecToState S) 12 12) := by
  rw [← foldl_Rnd]
  simp only [Hashes.TurboSHAKE.Internal.KP, keccak_p]
  congr 2

/-- **One `KP_bytes` is twelve `RndW` rounds on the word view.** -/
theorem wordsOf_KP_bytes (B : Bytes 200) :
    wordsOf (vecToState (BitVec.ofBytesLE (TurboSHAKE.KP_bytes B).toU8))
      = rounds (wordsOf (vecToState (BitVec.ofBytesLE B.toU8))) 12 12 := by
  rw [TurboSHAKE.KP_bytes, Bytes.toU8_ofU8, BitVec.ofBytesLE_toBytesLE, KP_eq,
    vecToState_stateToVec, wordsOf_RndIter]

/-- …and in the byte view the register array uses. -/
theorem leWordB_KP_bytes (B : Bytes 200) (x y : Fin 5) :
    leWordB (TurboSHAKE.KP_bytes B) (8 * idx x y)
      = rounds (fun x' y' => leWordB B (8 * idx x' y')) 12 12 x y := by
  rw [← vecToState_ofBytesLE, ← wordsOf_vecToState, ← wordsOf_apply, wordsOf_KP_bytes]

end Kopis.Avx2.Keccak
