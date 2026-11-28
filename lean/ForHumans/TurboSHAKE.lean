module

public import Wychelean.Hashes.TurboSHAKE

@[expose] public section

namespace Kopis

/-- A byte string, with `BitVec 8` bytes. The spec's `Bytes` has `UInt8` bytes. -/
abbrev Bytes (n : ℕ) := Vector (BitVec 8) n

/-- `UInt8` bytes from `BitVec 8` bytes. -/
def Bytes.toU8 {n : ℕ} (v : Bytes n) : Wychelean.ByteVec n := v.map UInt8.ofBitVec

/-- `BitVec 8` bytes from `UInt8` bytes. -/
def Bytes.ofU8 {n : ℕ} (v : Wychelean.ByteVec n) : Bytes n := v.map UInt8.toBitVec

namespace TurboSHAKE

open Wychelean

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

end TurboSHAKE

end Kopis
