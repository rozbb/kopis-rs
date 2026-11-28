import Proofs.Properties.ExpandSecretKey
open Aeneas Aeneas.Std Result RustKopisSerial
namespace Kopis.Properties
set_option maxHeartbeats 1000000

/-- The body of each size's `From<&[u8; 32]>` impl for `KemSecretKey`, generic in `L` and `MU`.
Each impl unfolds to this at its own `L` and `MU`. -/
noncomputable def expandSk (L MU : Usize) (sk : Array U8 32#usize) : Result (kem.KemSecretKey L) := do
  let (pke_sk, z, pke_pk, hash_pke_pk) ← pke.expand_secret_key L MU sk
  ok { seed := sk, z, pke_sk, kem_pk := { pke_pk, hash_pke_pk } }

/-- **Rust KEM key expansion matches the spec `ExpandSecretKey`.**  `expandSk`
runs `expand_secret_key` and packs the four outputs into a `KemSecretKey`; each field is
exactly the corresponding `ExpandSecretKey` component (the secret vector, the reject seed
`z`, the serialized public key, and its hash). -/
theorem expandSk_spec (L MU : Usize) (seed : Array U8 32#usize)
    (p : Kopis.Explicit.ParameterSet)
    (hℓ : Kopis.Explicit.ℓ p = L.val) (hμ : Kopis.Explicit.μ p = MU.val)
    (hMU : MU.val = 6 ∨ MU.val = 8 ∨ MU.val = 10)
    (hbuf : L.val * 320 + 32 ≤ 1312) (hfit : L.val * 10 * 256 ≤ Usize.max)
    (hL : L.val < 256) (_hL0 : 0 < L.val) :
    expandSk L MU seed
      ⦃ (ksk : kem.KemSecretKey L) =>
          (∃ S : Mat L 1#usize, ksk.pke_sk = nttFwdS S ∧
              toVector13 S = hℓ ▸ (Kopis.Explicit.ExpandSecretKey p (skBytes seed)).1 ∧
              SecretBounded S ((MU.val / 2 : ℕ) : ℤ)) ∧
          arrayToBytes ksk.z = (Kopis.Explicit.ExpandSecretKey p (skBytes seed)).2.1 ∧
          pkStructBytes ksk.kem_pk.pke_pk p hℓ = (Kopis.Explicit.ExpandSecretKey p (skBytes seed)).2.2.1 ∧
          arrayToBytes ksk.kem_pk.hash_pke_pk = (Kopis.Explicit.ExpandSecretKey p (skBytes seed)).2.2.2 ∧
          (∃ Amat : Mat L L, ksk.kem_pk.pke_pk.mat_a_ntt = nttFwdU Amat ∧
              toMatrix13 Amat = Kopis.Explicit.GenMat L.val (arrayToBytes ksk.kem_pk.pke_pk.matrix_seed) ∧
              UniformBounded Amat) ∧
          (∃ V : Mat L 1#usize, ksk.kem_pk.pke_pk.vec_ntt = nttFwdU V ∧
              UniformBounded V ∧
              vecBytesFlat ksk.kem_pk.pke_pk = Kopis.Explicit.serialize_vec 10 (toVecN 10 V)) ⦄ := by
  unfold expandSk
  -- `let*` splits each bundled existential into its witness followed by its conjuncts, so the
  -- pattern names 4 tuple components + 15 postcondition parts; regroup them to rebuild the
  -- three existentials.
  let* ⟨pke_sk, z, pke_pk, hash_pke_pk,
        S, hS1, hS2, hS3, hz, hpk, hhash,
        Am, hA1, hA2, hA3, V, hV1, hV2, hV3⟩ ←
    expand_secret_key_spec L MU seed p hℓ hμ hMU hbuf hfit hL
  exact ⟨⟨S, hS1, hS2, hS3⟩, hz, hpk, hhash, ⟨Am, hA1, hA2, hA3⟩, ⟨V, hV1, hV2, hV3⟩⟩


/-- **`expandSk` stores the secret key it was handed.**  `KemSecretKey`'s wire form
is the 32-byte seed it stores, so this is what makes a generated key persistable: reloading those
bytes (`as_bytes`) with `From<&[u8; 32]>` rebuilds the same key.  Nothing else in the development reads that field,
so nothing else pins it.

The binder names are deliberately unlike `expandSk_spec`'s: `scripts/gen_*_twins.py`
patches the call below to pass the extra `0 < L` the twins' `expand_secret_key_spec` wants, and
the patch anchors on this line's exact text. -/
theorem expandSk_stores_sk (L MU : Usize) (sd : Array U8 32#usize)
    (p : Kopis.Explicit.ParameterSet)
    (hl : Kopis.Explicit.ℓ p = L.val) (hm : Kopis.Explicit.μ p = MU.val)
    (hmu : MU.val = 6 ∨ MU.val = 8 ∨ MU.val = 10)
    (hb : L.val * 320 + 32 ≤ 1312) (hf : L.val * 10 * 256 ≤ Usize.max)
    (hlt : L.val < 256) (_hl0 : 0 < L.val) :
    expandSk L MU sd
      ⦃ (ksk : kem.KemSecretKey L) => arrayToBytes ksk.seed = arrayToBytes sd ⦄ := by
  unfold expandSk
  apply WP.spec_bind (expand_secret_key_spec L MU sd p hl hm hmu hb hf hlt)
  rintro ⟨_, _, _, _⟩ -
  exact (WP.spec_ok _).mpr rfl

/-- **… and `as_bytes()` hands it back.**  The accessor is `ok self.seed`, so this is the previous
lemma read through the public entry point. -/
theorem expandSk_then_as_bytes (L MU : Usize) (sd : Array U8 32#usize)
    (p : Kopis.Explicit.ParameterSet)
    (hl : Kopis.Explicit.ℓ p = L.val) (hm : Kopis.Explicit.μ p = MU.val)
    (hmu : MU.val = 6 ∨ MU.val = 8 ∨ MU.val = 10)
    (hb : L.val * 320 + 32 ≤ 1312) (hf : L.val * 10 * 256 ≤ Usize.max)
    (hlt : L.val < 256) (hl0 : 0 < L.val) :
    (do let ksk ← expandSk L MU sd
        kem.KemSecretKey.as_bytes ksk)
      ⦃ (r : Array U8 32#usize) => arrayToBytes r = arrayToBytes sd ⦄ := by
  apply WP.spec_bind (expandSk_stores_sk L MU sd p hl hm hmu hb hf hlt hl0)
  rintro ksk h
  simp only [kem.KemSecretKey.as_bytes, WP.spec_ok]
  exact h


end Kopis.Properties
