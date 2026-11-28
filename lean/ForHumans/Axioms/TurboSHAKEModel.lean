import AeneasOutput.ExtractedRustSerial
import Proofs.TurboSHAKE
open Aeneas Aeneas.Std Result
open RustKopisSerial
open Kopis.TurboSHAKE (turboSHAKE128)

namespace Kopis.Properties

/-- Interpret a `List U8` as a spec byte vector. -/
def u8ListToBytes (l : List U8) : Bytes l.length :=
  Vector.ofFn fun (i : Fin l.length) => (l[i.val]).bv

/-! ## (A) TurboSHAKE stateful hasher — abstract model + trust-boundary axioms

`turboshake::TurboShake<RATE, DS>` and `TurboShakeReader<RATE>` are opaque Aeneas
externals.  We give them an abstract model: `hasherAbsorbed h` is the byte string
absorbed into `h` so far, and `readerModel r = (DS, absorbed)` records the domain
separator and absorbed message captured at `finalize_xof`.  The axioms below are
the RFC-9861 contract of the `turboshake` crate — the effort's trust boundary.

The `turboSHAKE128`/`turboSHAKE256` they mention need no review: `Kopis.Equiv.TurboSHAKE128_eq`
and `TurboSHAKE256_eq` prove them equal to the spec's own TurboSHAKE. What to audit here is the
stateful model: what is absorbed, and which window of the stream each `read` returns. -/

/-- Abstract state: the bytes absorbed into a hasher so far. -/
opaque hasherAbsorbed {RATE : Usize} {DS : U8} : turboshake.TurboShake RATE DS → List U8

/-- Abstract state of a finalized reader: `(domain separator, absorbed message)`. -/
opaque readerModel {RATE : Usize} : turboshake.TurboShakeReader RATE → U8 × List U8

/-- Abstract consumed-byte offset of a reader: how many XOF bytes have already been
squeezed.  A freshly-finalized reader has offset `0`; each `read` advances it. -/
opaque readerOffset {RATE : Usize} : turboshake.TurboShakeReader RATE → ℕ

/-- `default` yields a hasher with nothing absorbed.  The preconditions are the crate's own
`const` assertion, so nothing is claimed of a hasher that would not compile. -/
@[step] axiom hasher_default_spec (RATE : Usize) (DS : U8)
    (hRATE : RATE.val = 168 ∨ RATE.val = 136) (hDS : 1 ≤ DS.val ∧ DS.val ≤ 0x7F) :
    turboshake.TurboShake.Insts.CoreDefaultDefault.default RATE DS
      ⦃ (h : turboshake.TurboShake RATE DS) => hasherAbsorbed h = [] ⦄

/-- `update h s` appends `s` to the absorbed bytes. -/
@[step] axiom hasher_update_spec {RATE : Usize} {DS : U8}
    (h : turboshake.TurboShake RATE DS) (s : Slice U8) :
    turboshake.TurboShake.Insts.DigestUpdate.update h s
      ⦃ (h' : turboshake.TurboShake RATE DS) => hasherAbsorbed h' = hasherAbsorbed h ++ s.val ⦄

/-- `finalize_xof` freezes the domain separator and absorbed message into the reader,
which starts at consumed-offset `0`. -/
@[step] axiom hasher_finalize_spec {RATE : Usize} {DS : U8}
    (h : turboshake.TurboShake RATE DS) :
    turboshake.TurboShake.Insts.DigestExtendableOutputTurboShakeReader.finalize_xof h
      ⦃ (r : turboshake.TurboShakeReader RATE) =>
          readerModel r = (DS, hasherAbsorbed h) ∧ readerOffset r = 0 ⦄

/-- `read` (RATE = 168 ⇒ TurboSHAKE128) fills `out` with the next `out.length` bytes of
the XOF stream, starting at the reader's consumed offset, and advances that offset.  The
output is the `[offset, offset+len)` window of the squeeze, i.e. the length-`offset+len`
squeeze with its first `offset` bytes dropped (XOF prefix/streaming property, RFC-9861). -/
@[step] axiom reader_read168_spec
    (r : turboshake.TurboShakeReader 168#usize) (out : Slice U8) :
    turboshake.TurboShakeReader.Insts.DigestXofReader.read r out
      ⦃ (r' : turboshake.TurboShakeReader 168#usize) (out' : Slice U8) =>
          out'.length = out.length ∧
          out'.val.map (·.bv)
            = (turboSHAKE128 (u8ListToBytes (readerModel r).2) (readerModel r).1.bv
                (readerOffset r + out.length)).toList.drop (readerOffset r) ∧
          readerOffset r' = readerOffset r + out.length ∧
          readerModel r' = readerModel r ⦄

/-- `read` (RATE = 136 ⇒ TurboSHAKE256) fills `out` with the XOF output determined
by the reader's domain separator and absorbed message.  A `read` advances the consumed
offset but leaves the absorbed message and domain separator (`readerModel`) unchanged, so
several reads stream successive windows of the same squeeze (used by `expand_secret_key`). -/
@[step] axiom reader_read136_spec
    (r : turboshake.TurboShakeReader 136#usize) (out : Slice U8) :
    turboshake.TurboShakeReader.Insts.DigestXofReader.read r out
      ⦃ (r' : turboshake.TurboShakeReader 136#usize) (out' : Slice U8) =>
          out'.length = out.length ∧
          out'.val.map (·.bv)
            = (Kopis.TurboSHAKE.turboSHAKE256 (u8ListToBytes (readerModel r).2)
                (readerModel r).1.bv (readerOffset r + out.length)).toList.drop (readerOffset r) ∧
          readerOffset r' = readerOffset r + out.length ∧
          readerModel r' = readerModel r ⦄

end Kopis.Properties
