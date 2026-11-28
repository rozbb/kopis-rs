module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Wychelean.Hashes.TurboSHAKE

@[expose] public section

/-! # TurboSHAKE on `BitVec 8` bytes

The proofs model bytes as `BitVec 8`, the spec as `UInt8`. This file restates Wychelean's
TurboSHAKE (RFC 9861) on `BitVec 8` byte vectors and proves the squeeze-stream facts the hash
bridges use. -/

namespace Kopis

/-- A byte string, with `BitVec 8` bytes. The spec's `Bytes` has `UInt8` bytes. -/
abbrev Bytes (n : ℕ) := Vector (BitVec 8) n

/-- The bits of a byte string, least significant first within each byte (FIPS 202 §B.1). -/
def bytesToBits {ℓ : ℕ} (B : Bytes ℓ) : Vector Bool (8 * ℓ) :=
  Vector.ofFn fun ⟨i, _⟩ => B[i / 8].toNat.testBit (i % 8)

/-- `UInt8` bytes from `BitVec 8` bytes. -/
def Bytes.toU8 {n : ℕ} (v : Bytes n) : Wychelean.ByteVec n := v.map UInt8.ofBitVec

/-- `BitVec 8` bytes from `UInt8` bytes. -/
def Bytes.ofU8 {n : ℕ} (v : Wychelean.ByteVec n) : Bytes n := v.map UInt8.toBitVec

@[simp] theorem Bytes.ofU8_toU8 {n : ℕ} (v : Bytes n) : Bytes.ofU8 v.toU8 = v := by
  apply Vector.ext; intro i hi; simp [Bytes.ofU8, Bytes.toU8]

@[simp] theorem Bytes.toU8_ofU8 {n : ℕ} (v : Wychelean.ByteVec n) : (Bytes.ofU8 v).toU8 = v := by
  apply Vector.ext; intro i hi; simp [Bytes.ofU8, Bytes.toU8]

namespace TurboSHAKE

open Wychelean Wychelean.Hashes.SHA3.Internal

/-- Keccak-p[1600, 12] on a 200-byte state. -/
def KP_bytes (s : Bytes 200) : Bytes 200 :=
  Bytes.ofU8 (BitVec.toBytesLE (n := 200) (Hashes.TurboSHAKE.Internal.KP (BitVec.ofBytesLE s.toU8)))

/-- TurboSHAKE with a `rate`-byte rate, i.e. capacity `1600 - 8 * rate` bits. -/
def turboSHAKE {m : ℕ} (rate : ℕ) (msg : Bytes m) (D : BitVec 8) (L : ℕ)
    (hrate : 0 < rate ∧ rate < 200 := by omega) : Bytes L :=
  Bytes.ofU8 (Hashes.TurboSHAKE.Internal.turboShake (1600 - 8 * rate) msg.toU8 (UInt8.ofBitVec D) L
    (by omega))

/-- TurboSHAKE128: rate 168 bytes. -/
def turboSHAKE128 {m : ℕ} (msg : Bytes m) (D : BitVec 8) (L : ℕ) : Bytes L :=
  turboSHAKE 168 msg D L

/-- TurboSHAKE256: rate 136 bytes. -/
def turboSHAKE256 {m : ℕ} (msg : Bytes m) (D : BitVec 8) (L : ℕ) : Bytes L :=
  turboSHAKE 136 msg D L

/-! ## The squeeze stream

Bit `j` of a squeeze is bit `j % r` of the state permuted `j / r` times. -/

theorem squeeze_getLsbD (f : BitVec b → BitVec b) (r : ℕ) (hr : 0 < r ∧ r < b) :
    ∀ (d : ℕ) (S : BitVec b) (j : ℕ), j < d →
      (squeeze f r S d hr).getLsbD j = (f^[j / r] S).getLsbD (j % r) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro S j hj
    rw [squeeze]
    by_cases h : d ≤ r
    · rw [dite_eq_left h, BitVec.getLsbD_extractLsb', Nat.div_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Function.iterate_zero_apply]
      simp [hj]
    · rw [dite_eq_right h]
      simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases hjr : j < r
      · rw [ite_eq_left hjr, BitVec.getLsbD_extractLsb', Nat.div_eq_of_lt hjr,
          Nat.mod_eq_of_lt hjr, Function.iterate_zero_apply]
        simp [hjr]
      · have h1 : (j - r) / r + 1 = j / r := (Nat.div_eq_sub_div hr.1 (by omega)).symm
        have h2 : (j - r) % r = j % r := (Nat.mod_eq_sub_mod (by omega)).symm
        rw [ite_eq_right hjr, ih (d - r) (by omega) (f S) (j - r) (by omega),
          ← Function.iterate_succ_apply, Nat.succ_eq_add_one, h1, h2]

/-! ## Bytes and bits -/

theorem KP_bytes_ofBits (S : BitVec 1600) :
    KP_bytes (Bytes.ofU8 (BitVec.toBytesLE (n := 200) S))
      = Bytes.ofU8 (BitVec.toBytesLE (n := 200) (Hashes.TurboSHAKE.Internal.KP S)) := by
  simp only [KP_bytes, Bytes.toU8_ofU8, BitVec.ofBytesLE_toBytesLE]

theorem KP_bytes_iterate (k : ℕ) (S : BitVec 1600) :
    KP_bytes^[k] (Bytes.ofU8 (BitVec.toBytesLE (n := 200) S))
      = Bytes.ofU8 (BitVec.toBytesLE (n := 200) (Hashes.TurboSHAKE.Internal.KP^[k] S)) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, KP_bytes_ofBits, ih, ← Function.iterate_succ_apply]

/-- Bit `k` of byte `i` of a `toBytesLE` view, as `BitVec 8`. -/
theorem getLsbD_ofU8_toBytesLE {n : ℕ} (S : BitVec (8 * n)) (i : ℕ) (hi : i < n) (k : ℕ)
    (hk : k < 8) : ((Bytes.ofU8 (BitVec.toBytesLE S))[i]).getLsbD k = S.getLsbD (8 * i + k) := by
  simp only [Bytes.ofU8, Vector.getElem_map]
  exact BitVec.getLsbD_toBytesLE S i hi k hk

theorem div_mod_eight (i k rate : ℕ) (hk : k < 8) (hr : 0 < rate) :
    (8 * i + k) / (8 * rate) = i / rate ∧ (8 * i + k) % (8 * rate) = 8 * (i % rate) + k := by
  have h := Nat.div_add_mod i rate
  have hs := Nat.mod_lt i hr
  refine (Nat.div_mod_unique (by omega)).mpr ⟨?_, by omega⟩
  conv_rhs => rw [← h]
  ring

/-- The state `turboSHAKE` squeezes from, as bytes. -/
def absorbed (rate : ℕ) {m : ℕ} (msg : Bytes m) (D : BitVec 8) : Bytes 200 :=
  Bytes.ofU8 (BitVec.toBytesLE (n := 200)
    (absorb Hashes.TurboSHAKE.Internal.KP (8 * rate)
      (Hashes.TurboSHAKE.Internal.domainSuffix (UInt8.ofBitVec D) ++ BitVec.ofBytesLE msg.toU8)))

/-- Byte `i` of `turboSHAKE` is byte `i % rate` of the absorbed state permuted `i / rate` times. -/
theorem turboSHAKE_getElem (rate : ℕ) {m : ℕ} (msg : Bytes m) (D : BitVec 8) (L : ℕ)
    (hrate : 0 < rate ∧ rate < 200) (i : ℕ) (hi : i < L) :
    (turboSHAKE rate msg D L hrate)[i]
      = (KP_bytes^[i / rate] (absorbed rate msg D))[i % rate]'(by
          have := Nat.mod_lt i hrate.1; omega) := by
  have hr : 1600 - (1600 - 8 * rate) = 8 * rate := by omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [absorbed, KP_bytes_iterate, getLsbD_ofU8_toBytesLE _ _ (by have := Nat.mod_lt i hrate.1; omega)
    _ hk]
  simp only [turboSHAKE, Hashes.TurboSHAKE.Internal.turboShake, sponge]
  rw [getLsbD_ofU8_toBytesLE _ _ hi _ hk, squeeze_getLsbD _ _ _ _ _ _ (by omega), hr,
    (div_mod_eight i k rate hk hrate.1).1, (div_mod_eight i k rate hk hrate.1).2]

/-- **XOF prefix property.**  Byte `i` of a `turboSHAKE` squeeze does not depend on the total
requested length. -/
theorem turboSHAKE_getElem_prefix (rate : ℕ) {m : ℕ} (msg : Bytes m) (D : BitVec 8)
    (a b i : ℕ) (hia : i < a) (hib : i < b) (hrate : 0 < rate ∧ rate < 200) :
    (turboSHAKE rate msg D a hrate)[i]'hia = (turboSHAKE rate msg D b hrate)[i]'hib := by
  rw [turboSHAKE_getElem _ _ _ _ _ _ hia, turboSHAKE_getElem _ _ _ _ _ _ hib]

theorem turboSHAKE256_getElem_prefix {m : ℕ} (msg : Bytes m) (D : BitVec 8) (a b i : ℕ)
    (hia : i < a) (hib : i < b) :
    (turboSHAKE256 msg D a)[i]'hia = (turboSHAKE256 msg D b)[i]'hib :=
  turboSHAKE_getElem_prefix 136 msg D a b i hia hib (by omega)

/-! ## One-block absorption

Every Kopis call hashes a message that fits, with its domain separator, strictly inside one block.
Then the absorbed state is the block laid into a zero state with the `0x80` pad bit set, permuted
once. -/

theorem padLen_one_block (r n : ℕ) (h : n + 2 ≤ r) : padLen r n = r - n := by
  simp only [padLen, padLen.j]
  have : (-(n : Int) - 2) % (r : Int) = (r : Int) - n - 2 := by
    rw [show (-(n : Int) - 2) = ((r : Int) - n - 2) + (r : Int) * (-1) by ring,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]; omega

theorem blocks_one (r n : ℕ) (h : n + 2 ≤ r) : (n + padLen r n) / r = 1 := by
  rw [padLen_one_block r n h, show n + (r - n) = r by omega, Nat.div_self (by omega)]

theorem foldl_one {α : Type} (f : α → Fin 1 → α) (x : α) : Fin.foldl 1 f x = f x 0 := by
  simp [Fin.foldl_succ]

theorem pad_getLsbD (r n q : ℕ) :
    («pad10*1» r n).getLsbD q = (q == 0 || q == padLen.j r n + 1) := by
  simp only [«pad10*1», BitVec.getLsbD_append]
  by_cases h0 : q = 0
  · subst h0; simp
  · by_cases h1 : q < padLen.j r n + 1
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [BitVec.getLsbD_zero, h0]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases h2 : q = padLen.j r n + 1
      · subst h2; simp
      · have h3 : q - 1 - padLen.j r n ≠ 0 := by omega
        simp [h0, h2, h3]

theorem absorbed_oneBlock (rate : ℕ) {m : ℕ} (msg : Bytes m) (D : BitVec 8)
    (hrate : 0 < rate ∧ rate < 200) (hfit : m + 1 < rate) (hD : 0 < D.toNat ∧ D.toNat < 0x80)
    (st : Bytes 200)
    (hst : ∀ j < 200, st[j]! = if j < m then msg[j]! else if j = m then D
        else if j = rate - 1 then (0x80 : BitVec 8) else 0) :
    absorbed rate msg D = KP_bytes st := by
  have hDv : (UInt8.ofBitVec D).toNat = D.toNat := rfl
  have hℓ : (UInt8.ofBitVec D).toNat.log2 < 7 := by
    rw [hDv, Nat.log2_lt (by omega)]; omega
  unfold absorbed KP_bytes
  congr 2
  simp only [absorb]
  generalize hk : ((UInt8.ofBitVec D).toNat.log2 + 8 * m
    + padLen (8 * rate) ((UInt8.ofBitVec D).toNat.log2 + 8 * m)) / (8 * rate) = k
  rw [blocks_one _ _ (by omega)] at hk
  subst hk
  rw [foldl_one]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro p hp
  have hb : (b : ℕ) = 1600 := rfl
  have hpl := padLen_one_block (8 * rate) ((UInt8.ofBitVec D).toNat.log2 + 8 * m) (by omega)
  simp only [padLen] at hpl
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', Fin.val_zero, Nat.zero_mul, Nat.zero_add, BitVec.getLsbD_append,
    pad_getLsbD, Hashes.TurboSHAKE.Internal.domainSuffix]
  rw [BitVec.getLsbD_ofBytesLE st.toU8 p (by omega)]
  simp only [Bytes.toU8, Vector.getElem_map]
  have hstp := hst (p / 8) (by omega)
  rw [getElem!_pos st (p / 8) (by omega)] at hstp
  rw [hstp]
  have htop : D.getLsbD (UInt8.ofBitVec D).toNat.log2 = true := by
    rw [hDv, ← BitVec.testBit_toNat]; exact Nat.testBit_log2 (by omega)
  have habove : ∀ t, (UInt8.ofBitVec D).toNat.log2 < t → D.getLsbD t = false := by
    intro t ht
    rw [← BitVec.testBit_toNat]
    apply Nat.testBit_lt_two_pow
    rw [hDv] at ht
    calc D.toNat < 2 ^ (D.toNat.log2 + 1) := Nat.lt_log2_self
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
  generalize (UInt8.ofBitVec D).toNat.log2 = l at *
  generalize padLen.j (8 * rate) (l + 8 * m) = J at *
  have hz : (0 : BitVec b).getLsbD p = false := by simp
  simp only [hz, Bool.false_xor, show decide (p < b) = true by simp; omega, Bool.true_and]
  by_cases h1 : p < 8 * m
  · have h8 : p / 8 < m := by omega
    simp only [h1, h8, show p < l + 8 * m by omega, show p < 8 * rate by omega, decide_true,
      Bool.true_and, ↓reduceIte, BitVec.getLsbD_ofBytesLE _ _ h1, getElem!_pos msg (p / 8) h8,
      Vector.getElem_map]
  by_cases h2 : p < 8 * m + 8
  · have h8 : p / 8 = m := by omega
    have hmod : p % 8 = p - 8 * m := by omega
    simp only [h1, h8, show ¬ m < m by omega, show p < 8 * rate by omega, decide_true,
      Bool.true_and, ↓reduceIte, hmod]
    by_cases h3 : p - 8 * m < l
    · simp [show p < l + 8 * m by omega, h3]
    · by_cases h4 : p - 8 * m = l
      · rw [h4, htop]; simp; omega
      · rw [habove _ (by omega)]; simp; omega
  · have h8 : ¬ p / 8 < m := by omega
    have h8' : ¬ p / 8 = m := by omega
    simp only [h8, h8', ↓reduceIte, show ¬ p < l + 8 * m by omega]
    by_cases h5 : p < 8 * rate
    · simp only [h5, decide_true, Bool.true_and]
      by_cases h6 : p / 8 = rate - 1
      · simp only [h6, ↓reduceIte]
        by_cases h7 : p % 8 = 7
        · rw [h7]; simp; omega
        · have : (128 : BitVec 8).getLsbD (p % 8) = false := by
            have : p % 8 < 7 := by omega
            interval_cases (p % 8) <;> decide
          rw [this]; simp; omega
      · simp only [h6, ↓reduceIte]; simp; omega
    · have : ¬ p / 8 = rate - 1 := by omega
      simp [h5, this]
/-- **One-block `turboSHAKE`.**  When the message and its domain separator fit strictly inside one
rate-sized block, byte `i` of the output is byte `i % rate` of the padded block permuted
`i / rate + 1` times. -/
theorem turboSHAKE_oneBlock_getElem {mLen : ℕ} (rate : ℕ) (msg : Bytes mLen) (D : BitVec 8)
    (outLen : ℕ) (hrate : 0 < rate ∧ rate < 200) (hfit : mLen + 1 < rate)
    (hD : 0 < D.toNat ∧ D.toNat < 0x80) (st : Bytes 200)
    (hst : ∀ j < 200, st[j]! =
        if j < mLen then msg[j]!
        else if j = mLen then D
        else if j = rate - 1 then (0x80 : BitVec 8)
        else 0)
    (i : ℕ) (hi : i < outLen) :
    (turboSHAKE rate msg D outLen hrate)[i]! = (KP_bytes^[i / rate + 1] st)[i % rate]! := by
  have hlt : i % rate < 200 := by have := Nat.mod_lt i hrate.1; omega
  rw [getElem!_pos _ i hi, getElem!_pos _ (i % rate) hlt, turboSHAKE_getElem _ _ _ _ _ _ hi,
    absorbed_oneBlock rate msg D hrate hfit hD st hst, ← Function.iterate_succ_apply]

end TurboSHAKE
end Kopis

end
