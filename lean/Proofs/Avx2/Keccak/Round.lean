/-
  # Proofs/Avx2/Keccak/Round.lean — the Keccak round in word form.

  Wychelean's Keccak-p (FIPS 202 §3) keeps a state as 25 `BitVec 64` lanes and writes θ, ρ, π, χ
  and ι with `Vector.ofFn`, which is FIPS 202 read literally.  `src/backend/avx2/keccak.rs` computes the same
  steps on whole 64-bit registers, ping-ponging between arrays.

  This file restates each step mapping on `Words = Fin 5 → Fin 5 → BitVec 64` and proves it is
  Wychelean's, transported along `wordsOf`.  No intrinsic and no extracted constant appears here.

  After this, `Rnd` is `RndW` and the remaining gap to the SIMD code is scheduling — the fused
  ρ-π-χ of `keccak.rs`'s `chi_row!` and the deferred θ xor — which `Fused.lean` addresses.
-/
import Proofs.Avx2.Keccak.Bits
import Wychelean.Permutations.Keccak.Properties

namespace Kopis.Avx2.Keccak

open Wychelean.Permutations.Keccak

set_option maxHeartbeats 1000000

/-! ## The word view of a state -/

/-- A Keccak state as 25 words, indexed by the FIPS coordinates. -/
abbrev Words := Fin 5 → Fin 5 → BitVec 64

/-- The word view of a Keccak-p[1600] state. -/
def wordsOf (A : State .w1600) : Words := fun x y => A[x][y]

@[simp] theorem wordsOf_apply (A : State .w1600) (x y : Fin 5) : wordsOf A x y = A[x][y] := rfl

/-! ## θ (§3.2.1)

The column parity `C x` and the mixing term `D x = C (x-1) ⊕ rotl 1 (C (x+1))`.  `keccak.rs`
computes exactly these five `d` vectors up front and then defers the per-lane xor into
`chi_row!`; that deferral is a rearrangement of `θW` and is handled downstream. -/

/-- Column parity: the xor of a column's five lanes. -/
def parity (W : Words) (x : Fin 5) : BitVec 64 :=
  W x 0 ^^^ W x 1 ^^^ W x 2 ^^^ W x 3 ^^^ W x 4

/-- θ's mixing term. -/
def dTerm (W : Words) (x : Fin 5) : BitVec 64 :=
  parity W (x - 1) ^^^ (parity W (x + 1)).rotateLeft 1

def θW (W : Words) : Words := fun x y => W x y ^^^ dTerm W x

theorem wordsOf_θ (A : State .w1600) : wordsOf (θ A) = θW (wordsOf A) := by
  funext x y
  simp only [wordsOf_apply, θ, θW, dTerm, parity, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

/-! ## ρ (§3.2.2) — rotate each lane by its offset -/

def ρW (W : Words) : Words := fun x y => (W x y).rotateLeft (ρ.Offsets[x][y] % 64)

theorem wordsOf_ρ (A : State .w1600) : wordsOf (ρ A) = ρW (wordsOf A) := by
  funext x y
  simp only [wordsOf_apply, ρ, ρW, Fin.getElem_fin, Vector.getElem_ofFn]
  simp only [BitVec.rotateLeft, Nat.mod_mod]
  rfl

/-! ## π (§3.2.3) — the lane permutation -/

def πW (W : Words) : Words := fun x y => W (x + 3 * y) x

theorem wordsOf_π (A : State .w1600) : wordsOf (π A) = πW (wordsOf A) := by
  funext x y
  simp only [wordsOf_apply, π, πW, Fin.getElem_fin, Vector.getElem_ofFn]

/-! ## χ (§3.2.4) — the only nonlinear step

`(¬a) ∧ b` is one `vpandn`, which is why `keccak.rs` writes it in that order. -/

def χW (W : Words) : Words := fun x y => W x y ^^^ ((~~~W (x + 1) y) &&& W (x + 2) y)

theorem wordsOf_χ (A : State .w1600) : wordsOf (χ A) = χW (wordsOf A) := by
  funext x y
  simp only [wordsOf_apply, χ, χW, Fin.getElem_fin, Vector.getElem_ofFn]

/-! ## ι (§3.2.5) — the round constant, added to lane (0, 0) only -/

/-- The round constant as a word.  `keccak::round_const` broadcasts `RC[24 - ROUNDS + round]`
across the sponges; that it is *this* word is `Const.lean`'s business. -/
def rcWord (iᵣ : Nat) : BitVec 64 := ι.RC .w1600 iᵣ

def ιW (W : Words) (iᵣ : Nat) : Words :=
  fun x y => if x = 0 ∧ y = 0 then W x y ^^^ rcWord iᵣ else W x y

theorem wordsOf_ι (A : State .w1600) (iᵣ : Nat) : wordsOf (ι iᵣ A) = ιW (wordsOf A) iᵣ := by
  funext x y
  simp only [wordsOf_apply, ι, ιW, rcWord, Fin.getElem_fin, Vector.getElem_ofFn]

/-! ## The round -/

def RndW (W : Words) (iᵣ : Nat) : Words := ιW (χW (πW (ρW (θW W)))) iᵣ

/-- **The spec round is the word round.**  Everything above, composed. -/
theorem wordsOf_Rnd (A : State .w1600) (iᵣ : Nat) :
    wordsOf (Rnd A iᵣ) = RndW (wordsOf A) iᵣ := by
  simp only [Rnd, RndW, Function.comp, wordsOf_ι, wordsOf_χ, wordsOf_π, wordsOf_ρ, wordsOf_θ]

/-! ## Iterated rounds

`keccak_p .w1600 nr` runs `Rnd` at round indices `12 + 2ℓ - nr … 12 + 2ℓ`.  `keccak.rs::permute`
runs the same sequence two rounds at a time, ping-ponging between two register arrays, so what
its loop invariant needs is "`n` rounds starting at `start`" as a function of the state. -/

/-- `n` rounds of `RndW`, starting from round index `start`. -/
def rounds (W : Words) (start : ℕ) : ℕ → Words
  | 0 => W
  | n + 1 => rounds (RndW W start) (start + 1) n

@[simp] theorem rounds_zero (W : Words) (start : ℕ) : rounds W start 0 = W := rfl

theorem rounds_succ (W : Words) (start n : ℕ) :
    rounds W start (n + 1) = rounds (RndW W start) (start + 1) n := rfl

/-- Two rounds at a time — the step `permute`'s loop body takes. -/
theorem rounds_two (W : Words) (start n : ℕ) :
    rounds W start (n + 2) = rounds (RndW (RndW W start) (start + 1)) (start + 2) n := rfl

end Kopis.Avx2.Keccak
