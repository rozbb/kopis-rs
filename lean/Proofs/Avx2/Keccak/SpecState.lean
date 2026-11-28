/-
  # Proofs/Avx2/Keccak/SpecState.lean — the register state and the sponge state are the same state.

  The TurboSHAKE spec keeps the sponge state as 200 bytes and reaches the permutation through
  `BitVec.ofBytesLE` and Keccak's `vecToState`.  `keccak.rs` keeps it as 25 registers, each holding
  one 64-bit lane.  This file is the one lemma that says those are the same object, and it is the
  place an endianness error would have to hide:

  * FIPS 202 §B.1 (`ofBytesLE`) lays byte `i` out at bit positions `8i … 8i+7`, **LSB first**;
  * §3.1.2 (`vecToState`) puts bit `z` of lane `(x, y)` at position `64·(5y + x) + z`.

  Composing them, lane `(x, y)` is the little-endian 64-bit word at byte offset `8·(5y + x)` —
  which is `leWordB` at `8 * idx x y`, and `idx` is the same flat index `keccak.rs` stores the
  lane at.
-/
import Proofs.Avx2.Keccak.Absorb
import Proofs.TurboSHAKE
import Aeneas.Data.BitVec

namespace Kopis.Avx2.Keccak

open Kopis.Avx2
open Wychelean Wychelean.Permutations.Keccak

set_option maxHeartbeats 1000000

/-- The little-endian 64-bit word at byte offset `off` of a byte string. -/
def leWordB {n : ℕ} (B : Bytes n) (off : ℕ) : BitVec 64 :=
  BitVec.ofFn fun z => (B[off + z.val / 8]!).getLsbD (z.val % 8)

theorem getLsbD_leWordB {n : ℕ} (B : Bytes n) (off z : ℕ) (hz : z < 64) :
    (leWordB B off).getLsbD z = (B[off + z / 8]!).getLsbD (z % 8) := by
  rw [BitVec.getLsbD_eq_getElem hz, leWordB, BitVec.getElem_ofFn]

/-- **The byte state, read as words, is the register view.**  FIPS 202 §B.1 lays bytes out
LSB-first and §3.1.2 puts bit `z` of lane `(x, y)` at position `64·(5y+x) + z`, so lane `(x, y)`
is the little-endian word at byte offset `8·(5y+x)`. -/
theorem vecToState_ofBytesLE (B : Bytes 200) (x y : Fin 5) :
    (vecToState (width := .w1600) (BitVec.ofBytesLE B.toU8))[x][y] = leWordB B (8 * idx x y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have hw : w Width.w1600 = 64 := rfl
  rw [hw] at hz
  rw [getLsbD_leWordB _ _ _ hz]
  have hx := x.isLt; have hy := y.isLt
  simp only [vecToState, Fin.getElem_fin, Vector.getElem_ofFn, BitVec.getLsbD_extractLsb', hw, hz,
    decide_true, Bool.true_and]
  rw [BitVec.getLsbD_ofBytesLE _ _ (by omega)]
  have hlt : 8 * idx x y + z / 8 < 200 := by simp only [idx]; omega
  rw [getElem!_pos B _ hlt]
  simp only [Bytes.toU8, Vector.getElem_map]
  have e1 : (64 * (5 * y.val + x.val) + z) / 8 = 8 * idx x y + z / 8 := by simp only [idx]; omega
  have e2 : (64 * (5 * y.val + x.val) + z) % 8 = z % 8 := by omega
  simp only [e1, e2]

theorem wordsOf_vecToState (B : Bytes 200) :
    wordsOf (vecToState (BitVec.ofBytesLE B.toU8)) = fun x y => leWordB B (8 * idx x y) := by
  funext x y; exact vecToState_ofBytesLE B x y

end Kopis.Avx2.Keccak
