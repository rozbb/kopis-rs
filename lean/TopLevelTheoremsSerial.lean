import Proofs.Serial

open Aeneas Aeneas.Std Result

namespace Kopis.TopLevelSerial

set_option maxRecDepth 8000

/-- We introduce the `⦃ … ⦄` postcondition notation. Whenever we use this, it means the computation
succeeds (no panic or UB), and has the property defined by `p`. This theorem isn't strictly
necessary, but it demonstrates the notation. -/
theorem triple_means_success {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ p ⦄) :
    ∃ v, x = ok v ∧ p v :=
  Kopis.Properties.triple_means_success h

/-- Converts a Rust `[u8; n]` to a spec byte array `𝔹 n` -/
def arrayToBytes {n : Usize} (a : Array U8 n) : 𝔹 (n : ℕ) :=
  Vector.ofFn fun (i : Fin (n : ℕ)) => UInt8.ofBitVec (a.val[i.val]'(by have := a.property; grind)).bv

/-- The three parameter sets, as an index to quantify over. -/
inductive Size | k512 | k768 | k1024

namespace Size

/-- The Rust const generic `ℓ`: the module rank. -/
def L : Size → Usize | .k512 => 2#usize | .k768 => 3#usize | .k1024 => 4#usize
/-- The spec's name for the same parameter set. -/
def ps : Size → Kopis.ParameterSet
  | .k512 => .Kopis_512 | .k768 => .Kopis_768 | .k1024 => .Kopis_1024
/-- Serialized public key, in bytes. -/
def pkLen : Size → Usize | .k512 => 672#usize | .k768 => 992#usize | .k1024 => 1312#usize
/-- Ciphertext, in bytes. -/
def ctLen : Size → Usize | .k512 => 736#usize | .k768 => 1088#usize | .k1024 => 1472#usize

/-- `KemSecretKey::from` at each size. -/
noncomputable def skFrom : (s : Size) →
    Array U8 32#usize → Result (RustKopisSerial.kem.KemSecretKey s.L)
  | .k512 => RustKopisSerial.kem.KemSecretKey2.Insts.CoreConvertFromShared0ArrayU832.from
  | .k768 => RustKopisSerial.kem.KemSecretKey3.Insts.CoreConvertFromShared0ArrayU832.from
  | .k1024 => RustKopisSerial.kem.KemSecretKey4.Insts.CoreConvertFromShared0ArrayU832.from

/-- `KemSecretKey::public_key` at each size. -/
noncomputable def publicKey : (s : Size) →
    RustKopisSerial.kem.KemSecretKey s.L → Result (RustKopisSerial.kem.KemPublicKey s.L)
  | .k512 => RustKopisSerial.impls.kopis512.KemSecretKey2.public_key
  | .k768 => RustKopisSerial.impls.kopis768.KemSecretKey3.public_key
  | .k1024 => RustKopisSerial.impls.kopis1024.KemSecretKey4.public_key

/-- `KemPublicKey::from_bytes` at each size. -/
noncomputable def fromBytes : (s : Size) →
    Array U8 s.pkLen → Result (RustKopisSerial.kem.KemPublicKey s.L)
  | .k512 => RustKopisSerial.impls.kopis512.KemPublicKey2.from_bytes
  | .k768 => RustKopisSerial.impls.kopis768.KemPublicKey3.from_bytes
  | .k1024 => RustKopisSerial.impls.kopis1024.KemPublicKey4.from_bytes

/-- `KemPublicKey::to_bytes` at each size.  This is the serializer a caller reaches for; it
allocates its own buffer, where `PkePublicKey::serialize` writes into one it is handed. -/
noncomputable def toBytes : (s : Size) →
    RustKopisSerial.kem.KemPublicKey s.L → Result (Array U8 s.pkLen)
  | .k512 => RustKopisSerial.impls.kopis512.KemPublicKey2.to_bytes
  | .k768 => RustKopisSerial.impls.kopis768.KemPublicKey3.to_bytes
  | .k1024 => RustKopisSerial.impls.kopis1024.KemPublicKey4.to_bytes

/-- `KemPublicKey::encapsulate_deterministic_inner` at each size. -/
noncomputable def encap : (s : Size) →
    RustKopisSerial.kem.KemPublicKey s.L → Array U8 32#usize →
      Result (Array U8 s.ctLen × RustKopisSerial.kem.SharedSecret)
  | .k512 => RustKopisSerial.impls.kopis512.KemPublicKey2.encapsulate_deterministic_inner
  | .k768 => RustKopisSerial.impls.kopis768.KemPublicKey3.encapsulate_deterministic_inner
  | .k1024 => RustKopisSerial.impls.kopis1024.KemPublicKey4.encapsulate_deterministic_inner

/-- `KemSecretKey::decapsulate` at each size. -/
noncomputable def decap : (s : Size) →
    RustKopisSerial.kem.KemSecretKey s.L → Array U8 s.ctLen →
      Result RustKopisSerial.kem.SharedSecret
  | .k512 => RustKopisSerial.impls.kopis512.KemSecretKey2.decapsulate
  | .k768 => RustKopisSerial.impls.kopis768.KemSecretKey3.decapsulate
  | .k1024 => RustKopisSerial.impls.kopis1024.KemSecretKey4.decapsulate

/-- The two ways a caller obtains a public key -/
inductive PkSource (s : Size)
  /-- From the secret key `sk`, via `KemSecretKey::from -> public_key` -/
  | keygen (sk : Array U8 32#usize)
  /-- From the serialized key `pk_bytes`, via `KemPublicKey::from_bytes` -/
  | fromBytes (pk_bytes : Array U8 s.pkLen)

/-- The public key a `PkSource` describes -/
noncomputable def mkPk (s : Size) : PkSource s → Result (RustKopisSerial.kem.KemPublicKey s.L)
  | .keygen sk => do let ksk ← s.skFrom sk
                     s.publicKey ksk
  | .fromBytes pk_bytes => s.fromBytes pk_bytes

-- The spec's sizes are the Rust ones
theorem pkSize (s : Size) : s.ps.PK_SIZE = s.pkLen.val := by cases s <;> rfl
theorem ctSize (s : Size) : s.ps.CT_SIZE = s.ctLen.val := by cases s <;> rfl

end Size

/-- keygen → pubkey → to_bytes matches the spec -/
theorem keygen_then_to_bytes : ∀ (s : Size) (sk : Array U8 32#usize),
    (do let ksk ← s.skFrom sk
        let kpk ← s.publicKey ksk
        s.toBytes kpk)
      ⦃ (r : Array U8 s.pkLen) =>
          (arrayToBytes r).toList = (Kopis.SkToPk s.ps (arrayToBytes sk)).toList ⦄
  | .k512, sk => Kopis.Properties.kopis512_keygen_to_bytes_spec sk
  | .k768, sk => Kopis.Properties.kopis768_keygen_to_bytes_spec sk
  | .k1024, sk => Kopis.Properties.kopis1024_keygen_to_bytes_spec sk

/-- keygen → pubkey → encapsulate matches the spec -/
theorem keygen_then_encapsulate : ∀ (s : Size) (sk randomness : Array U8 32#usize),
    (do let ksk ← s.skFrom sk
        let kpk ← s.publicKey ksk
        s.encap kpk randomness)
      ⦃ (ct : Array U8 s.ctLen) (ss : RustKopisSerial.kem.SharedSecret) =>
          let (spec_ss, spec_ct) := Kopis.KemEncap s.ps (arrayToBytes randomness)
                                      (Kopis.SkToPk s.ps (arrayToBytes sk))
          arrayToBytes ct = s.ctSize ▸ spec_ct ∧
          arrayToBytes ss = spec_ss ⦄
  | .k512, sk, randomness => Kopis.Properties.kopis512_keygen_encap_spec sk randomness
  | .k768, sk, randomness => Kopis.Properties.kopis768_keygen_encap_spec sk randomness
  | .k1024, sk, randomness => Kopis.Properties.kopis1024_keygen_encap_spec sk randomness

/-- from_bytes → encapsulate matches the spec -/
theorem from_bytes_then_encapsulate : ∀ (s : Size) (pk_bytes : Array U8 s.pkLen)
    (randomness : Array U8 32#usize),
    (do let kpk ← s.fromBytes pk_bytes
        s.encap kpk randomness)
      ⦃ (ct : Array U8 s.ctLen) (ss : RustKopisSerial.kem.SharedSecret) =>
          let (spec_ss, spec_ct) := Kopis.KemEncap s.ps (arrayToBytes randomness)
                                      (s.pkSize ▸ arrayToBytes pk_bytes)
          arrayToBytes ct = s.ctSize ▸ spec_ct ∧
          arrayToBytes ss = spec_ss ⦄
  | .k512, pk, r => Kopis.Properties.kopis512_from_bytes_encap_spec pk r
  | .k768, pk, r => Kopis.Properties.kopis768_from_bytes_encap_spec pk r
  | .k1024, pk, r => Kopis.Properties.kopis1024_from_bytes_encap_spec pk r

/-- pk from_bytes → to_bytes is the identity on bytes. Note this doesn't actually make any reference to
the spec. That's because the spec's API only ever represents public keys as byte strings, so there's
really no notion of (de)serialization. Instead, we just check that the Rust impl's notion of public
key is consistent with itself. -/
theorem pk_from_bytes_then_to_bytes : ∀ (s : Size) (pk_bytes : Array U8 s.pkLen),
    (do let kpk ← s.fromBytes pk_bytes
        s.toBytes kpk)
      ⦃ (r : Array U8 s.pkLen) => arrayToBytes r = arrayToBytes pk_bytes ⦄
  | .k512, pk => Kopis.Properties.kopis512_from_bytes_to_bytes_spec pk
  | .k768, pk => Kopis.Properties.kopis768_from_bytes_to_bytes_spec pk
  | .k1024, pk => Kopis.Properties.kopis1024_from_bytes_to_bytes_spec pk

/-- pk == pk' exactly when their to_bytes outputs are equal, wherever each key came from. Keygen and
from_bytes build different internal representations of the same key, so this checks that `==`
looks only at the parts that determine the bytes. -/
theorem pk_eq_iff_bytes_eq : ∀ (s : Size) (a b : s.PkSource),
    (do let x ← s.mkPk a
        let y ← s.mkPk b
        let e ← RustKopisSerial.kem.KemPublicKey.Insts.CoreCmpPartialEqKemPublicKey.eq x y
        let xb ← s.toBytes x
        let yb ← s.toBytes y
        ok (e, xb, yb))
      ⦃ (e : Bool) (xb : Array U8 s.pkLen) (yb : Array U8 s.pkLen) =>
          (e = true ↔ arrayToBytes xb = arrayToBytes yb) ⦄
  | .k512, a, b => Kopis.Properties.kopis512_pk_eq_iff_bytes_eq _
      (fun | .keygen sk => .keygen sk | .fromBytes pk => .fromBytes pk) a b
  | .k768, a, b => Kopis.Properties.kopis768_pk_eq_iff_bytes_eq _
      (fun | .keygen sk => .keygen sk | .fromBytes pk => .fromBytes pk) a b
  | .k1024, a, b => Kopis.Properties.kopis1024_pk_eq_iff_bytes_eq _
      (fun | .keygen sk => .keygen sk | .fromBytes pk => .fromBytes pk) a b

/-- sk from_bytes → to_bytes is the identity on bytes. Similar to above, this doesn't make any
reference to the spec because the spec only ever represents sk as a 32B bytestring. -/
theorem sk_from_bytes_then_to_bytes : ∀ (s : Size) (sk : Array U8 32#usize),
    (do let ksk ← s.skFrom sk
        RustKopisSerial.kem.KemSecretKey.as_bytes ksk)
      ⦃ (r : Array U8 32#usize) => arrayToBytes r = arrayToBytes sk ⦄
  | .k512, sk => Kopis.Properties.kopis512_sk_from_bytes_to_bytes_spec sk
  | .k768, sk => Kopis.Properties.kopis768_sk_from_bytes_to_bytes_spec sk
  | .k1024, sk => Kopis.Properties.kopis1024_sk_from_bytes_to_bytes_spec sk

/-- keygen → decapsulate matches the spec -/
theorem keygen_then_decapsulate : ∀ (s : Size) (sk : Array U8 32#usize)
    (ek : Array U8 s.ctLen),
    (do let ksk ← s.skFrom sk
        s.decap ksk ek)
      ⦃ (r : RustKopisSerial.kem.SharedSecret) =>
          arrayToBytes r
            = Kopis.KemDecap s.ps (arrayToBytes sk)
                (s.ctSize ▸ arrayToBytes ek) ⦄
  | .k512, sk, ek => Kopis.Properties.kopis512_keygen_decap_spec sk ek
  | .k768, sk, ek => Kopis.Properties.kopis768_keygen_decap_spec sk ek
  | .k1024, sk, ek => Kopis.Properties.kopis1024_keygen_decap_spec sk ek

end Kopis.TopLevelSerial
