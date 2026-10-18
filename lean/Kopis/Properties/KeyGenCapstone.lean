import Kopis.Properties.KeyGenHyps
import Kopis.Properties.Impls
import Kopis.Equiv
import Kopis.AeneasCompat
open Aeneas Aeneas.Std Result RustKopisSerial
namespace Kopis.Properties
set_option maxHeartbeats 4000000

/-! ## Unconditional decapsulation for a key-gen output.

Composing `expand_from_seed_spec` (key-gen = `ExpandSecretKey`) with the hypothesis
discharges (`keygen_hpkvec/hpkmat/hpkh`) removes ALL the structural side-conditions from
the decapsulation wrappers: for a secret key produced by `expand_from_seed` from a seed,
`decapsulate` computes exactly `KemDecap` of that seed. -/

/-- **Kopis-512: key-gen then decapsulate matches `KemDecap` (fully unconditional).** -/
theorem kopis512_keygen_decap_spec_explicit (seed : Array U8 32#usize) (ek : Array U8 736#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 2#usize 10#usize seed
        impls.kopis512.KemSecretKey2.decapsulate ksk ek)
      ⦃ (r : kem.SharedSecret) =>
          arrayToBytes r
            = Kopis.Explicit.KemDecap .Kopis_512 (skBytes seed) ((arrayToBytes ek).cast rfl) ⦄ := by
  let* ⟨ksk, S, hSfwd, hSvec, hSbnd, hz, hpkb, hhash,
        Am, hAfwd, hAmat, hAbnd, V, hVfwd, hVbnd, hVbytes⟩ ← expand_from_seed_spec 2#usize 10#usize seed .Kopis_512
    rfl rfl (by decide) (by decide) (by scalar_tac) (by decide)
  exact kopis512_decapsulate_spec ksk ek (skBytes seed) (pkStructBytes ksk.kem_pk.pke_pk .Kopis_512 rfl)
    S hSfwd hSvec hSbnd hz hpkb
    V Am hVfwd hAfwd
    (keygen_hpkvec ksk.kem_pk.pke_pk V .Kopis_512 rfl (by decide) hVbytes) hVbnd
    (keygen_hpkmat ksk.kem_pk.pke_pk Am .Kopis_512 rfl (by decide) hAmat) hAbnd
    (keygen_hpkh ksk.kem_pk.pke_pk ksk.kem_pk.hash_pke_pk .Kopis_512 rfl (skBytes seed) hhash hpkb)


/-- `kopis512_keygen_decap_spec_explicit`, stated against `KopisSpec.lean`. -/
theorem kopis512_keygen_decap_spec (seed : Array U8 32#usize) (ek : Array U8 736#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 2#usize 10#usize seed
        impls.kopis512.KemSecretKey2.decapsulate ksk ek)
      ⦃ (r : kem.SharedSecret) =>
          arrayToSpecBytes r
            = Kopis.KemDecap .Kopis_512 (arrayToSpecBytes seed) ((arrayToSpecBytes ek).cast rfl) ⦄ := by
  refine WP.spec_mono (kopis512_keygen_decap_spec_explicit seed ek) fun r h => ?_
  simp only [arrayToSpecBytes_eq]
  erw [Kopis.Equiv.KemDecap_toU8_512]
  simp only [skBytes, Vector.cast_rfl] at h ⊢
  rw [h]

/-- **Kopis-768: key-gen then decapsulate matches `KemDecap` (fully unconditional).** -/
theorem kopis768_keygen_decap_spec_explicit (seed : Array U8 32#usize) (ek : Array U8 1088#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 3#usize 8#usize seed
        impls.kopis768.KemSecretKey3.decapsulate ksk ek)
      ⦃ (r : kem.SharedSecret) =>
          arrayToBytes r
            = Kopis.Explicit.KemDecap .Kopis_768 (skBytes seed) ((arrayToBytes ek).cast rfl) ⦄ := by
  let* ⟨ksk, S, hSfwd, hSvec, hSbnd, hz, hpkb, hhash,
        Am, hAfwd, hAmat, hAbnd, V, hVfwd, hVbnd, hVbytes⟩ ← expand_from_seed_spec 3#usize 8#usize seed .Kopis_768
    rfl rfl (by decide) (by decide) (by scalar_tac) (by decide)
  exact kopis768_decapsulate_spec ksk ek (skBytes seed) (pkStructBytes ksk.kem_pk.pke_pk .Kopis_768 rfl)
    S hSfwd hSvec hSbnd hz hpkb
    V Am hVfwd hAfwd
    (keygen_hpkvec ksk.kem_pk.pke_pk V .Kopis_768 rfl (by decide) hVbytes) hVbnd
    (keygen_hpkmat ksk.kem_pk.pke_pk Am .Kopis_768 rfl (by decide) hAmat) hAbnd
    (keygen_hpkh ksk.kem_pk.pke_pk ksk.kem_pk.hash_pke_pk .Kopis_768 rfl (skBytes seed) hhash hpkb)


/-- `kopis768_keygen_decap_spec_explicit`, stated against `KopisSpec.lean`. -/
theorem kopis768_keygen_decap_spec (seed : Array U8 32#usize) (ek : Array U8 1088#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 3#usize 8#usize seed
        impls.kopis768.KemSecretKey3.decapsulate ksk ek)
      ⦃ (r : kem.SharedSecret) =>
          arrayToSpecBytes r
            = Kopis.KemDecap .Kopis_768 (arrayToSpecBytes seed) ((arrayToSpecBytes ek).cast rfl) ⦄ := by
  refine WP.spec_mono (kopis768_keygen_decap_spec_explicit seed ek) fun r h => ?_
  simp only [arrayToSpecBytes_eq]
  erw [Kopis.Equiv.KemDecap_toU8_768]
  simp only [skBytes, Vector.cast_rfl] at h ⊢
  rw [h]
/-- **Kopis-1024: key-gen then decapsulate matches `KemDecap` (fully unconditional).** -/
theorem kopis1024_keygen_decap_spec_explicit (seed : Array U8 32#usize) (ek : Array U8 1472#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 4#usize 6#usize seed
        impls.kopis1024.KemSecretKey4.decapsulate ksk ek)
      ⦃ (r : kem.SharedSecret) =>
          arrayToBytes r
            = Kopis.Explicit.KemDecap .Kopis_1024 (skBytes seed) ((arrayToBytes ek).cast rfl) ⦄ := by
  let* ⟨ksk, S, hSfwd, hSvec, hSbnd, hz, hpkb, hhash,
        Am, hAfwd, hAmat, hAbnd, V, hVfwd, hVbnd, hVbytes⟩ ← expand_from_seed_spec 4#usize 6#usize seed .Kopis_1024
    rfl rfl (by decide) (by decide) (by scalar_tac) (by decide)
  exact kopis1024_decapsulate_spec ksk ek (skBytes seed) (pkStructBytes ksk.kem_pk.pke_pk .Kopis_1024 rfl)
    S hSfwd hSvec hSbnd hz hpkb
    V Am hVfwd hAfwd
    (keygen_hpkvec ksk.kem_pk.pke_pk V .Kopis_1024 rfl (by decide) hVbytes) hVbnd
    (keygen_hpkmat ksk.kem_pk.pke_pk Am .Kopis_1024 rfl (by decide) hAmat) hAbnd
    (keygen_hpkh ksk.kem_pk.pke_pk ksk.kem_pk.hash_pke_pk .Kopis_1024 rfl (skBytes seed) hhash hpkb)


/-- `kopis1024_keygen_decap_spec_explicit`, stated against `KopisSpec.lean`. -/
theorem kopis1024_keygen_decap_spec (seed : Array U8 32#usize) (ek : Array U8 1472#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 4#usize 6#usize seed
        impls.kopis1024.KemSecretKey4.decapsulate ksk ek)
      ⦃ (r : kem.SharedSecret) =>
          arrayToSpecBytes r
            = Kopis.KemDecap .Kopis_1024 (arrayToSpecBytes seed) ((arrayToSpecBytes ek).cast rfl) ⦄ := by
  refine WP.spec_mono (kopis1024_keygen_decap_spec_explicit seed ek) fun r h => ?_
  simp only [arrayToSpecBytes_eq]
  erw [Kopis.Equiv.KemDecap_toU8_1024]
  simp only [skBytes, Vector.cast_rfl] at h ⊢
  rw [h]
/-- `SkToPk` unfolds definitionally to the public-key component of `ExpandSecretKey`. Proved
here (cheaply, by `rfl`) *before* the local-irreducible attribute below, so the
`keygen_encap` composites can bridge the two forms by rewriting with this equation rather than
by a `whnf` that would unfold the huge spec term. -/
theorem skToPk_eq (p : Kopis.Explicit.ParameterSet) (sk : Bytes 32) :
    Kopis.Explicit.SkToPk p sk = (Kopis.Explicit.ExpandSecretKey p sk).2.2.1 := rfl

-- The three `keygen_encap_spec` composites below check the `keygen_hpk*` facts against
-- `encapsulate_deterministic_spec`'s expected types over the huge spec-level `KemEncap` /
-- `ExpandSecretKey` / `SkToPk` terms.  Making those three spec definitions *locally* irreducible
-- stops `whnf`/`kabstract` from unfolding them during elaboration — which is exactly what
-- otherwise blows up — while the proofs only ever touch them through `skToPk_eq` and the
-- already-compiled specs.  (The decapsulation capstones above are unaffected: this attribute
-- takes effect only from here onward in the file.)
attribute [local irreducible]
  Kopis.Explicit.SkToPk Kopis.Explicit.KemEncap Kopis.Explicit.ExpandSecretKey

/-- Kopis-512 `public_key` (the impls wrapper) hands back the stored `kem_pk`. -/
theorem kopis512_public_key_spec (self : kem.KemSecretKey 2#usize) :
    impls.kopis512.KemSecretKey2.public_key self
      ⦃ (kpk : kem.KemPublicKey 2#usize) =>
          kpk.pke_pk = self.kem_pk.pke_pk ∧ kpk.hash_pke_pk = self.kem_pk.hash_pke_pk ⦄ := by
  unfold impls.kopis512.KemSecretKey2.public_key
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Kopis-512: key-gen → derive public key → encapsulate matches `KemEncap` (unconditional).** -/
theorem kopis512_keygen_encap_spec_explicit (seed randomness : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 2#usize 10#usize seed
        let kpk ← impls.kopis512.KemSecretKey2.public_key ksk
        impls.kopis512.KemPublicKey2.encapsulate_deterministic kpk randomness)
      ⦃ (r : Array U8 736#usize × kem.SharedSecret) =>
          arrayToBytes r.1 = (Kopis.Explicit.KemEncap .Kopis_512 ((arrayToBytes randomness).cast rfl)
              (Kopis.Explicit.SkToPk .Kopis_512 (skBytes seed))).2
          ∧ arrayToBytes r.2 = (Kopis.Explicit.KemEncap .Kopis_512 ((arrayToBytes randomness).cast rfl)
              (Kopis.Explicit.SkToPk .Kopis_512 (skBytes seed))).1 ⦄ := by
  let* ⟨ksk, S, hSfwd, hSvec, hSbnd, hz, hpkb, hhash,
        Am, hAfwd, hAmat, hAbnd, V, hVfwd, hVbnd, hVbytes⟩ ← expand_from_seed_spec 2#usize 10#usize seed .Kopis_512
    rfl rfl (by decide) (by decide) (by scalar_tac) (by decide)
  let* ⟨kpk, hkvec, hkhash⟩ ← kopis512_public_key_spec ksk
  have hpk3 : pkStructBytes kpk.pke_pk .Kopis_512 rfl
      = Kopis.Explicit.SkToPk .Kopis_512 (skBytes seed) := by
    rw [hkvec, skToPk_eq]; exact hpkb
  let* ⟨r, hc, hk⟩ ← kopis512_encapsulate_deterministic_spec kpk randomness
    (pkStructBytes kpk.pke_pk .Kopis_512 rfl)
    V Am (by rw [hkvec]; exact hVfwd) (by rw [hkvec]; exact hAfwd)
    (keygen_hpkvec kpk.pke_pk V .Kopis_512 rfl (by decide) (by rw [hkvec]; exact hVbytes))
    hVbnd
    (keygen_hpkmat kpk.pke_pk Am .Kopis_512 rfl (by decide) (by rw [hkvec]; exact hAmat))
    hAbnd
    (keygen_hpkh kpk.pke_pk kpk.hash_pke_pk .Kopis_512 rfl (skBytes seed) (by rw [hkhash]; exact hhash)
      (by rw [hkvec]; exact hpkb))
  -- Bridge `pkStructBytes … = SkToPk …` *through* the opaque `KemEncap` head with `congrArg`,
  -- so the enormous spec term is never `whnf`'d (which is what made the old `rw`/`generalize`
  -- version heartbeat-pathological).  `KemEncap` stays an opaque function symbol throughout.
  have hE := congrArg (Kopis.Explicit.KemEncap .Kopis_512 ((arrayToBytes randomness).cast rfl)) hpk3
  exact ⟨hc.trans (congrArg Prod.snd hE), hk.trans (congrArg Prod.fst hE)⟩


/-- `kopis512_keygen_encap_spec_explicit`, stated against `KopisSpec.lean`. -/
theorem kopis512_keygen_encap_spec (seed randomness : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 2#usize 10#usize seed
        let kpk ← impls.kopis512.KemSecretKey2.public_key ksk
        impls.kopis512.KemPublicKey2.encapsulate_deterministic kpk randomness)
      ⦃ (r : Array U8 736#usize × kem.SharedSecret) =>
          arrayToSpecBytes r.1 = (Kopis.KemEncap .Kopis_512 ((arrayToSpecBytes randomness).cast rfl)
              (Kopis.SkToPk .Kopis_512 (arrayToSpecBytes seed))).2
          ∧ arrayToSpecBytes r.2 = (Kopis.KemEncap .Kopis_512 ((arrayToSpecBytes randomness).cast rfl)
              (Kopis.SkToPk .Kopis_512 (arrayToSpecBytes seed))).1 ⦄ := by
  refine WP.spec_mono (kopis512_keygen_encap_spec_explicit seed randomness) fun r h => ?_
  simp only [arrayToSpecBytes_eq]
  erw [Kopis.Equiv.SkToPk_toU8_512, Kopis.Equiv.KemEncap_toU8_512]
  exact ⟨congrArg Bytes.toU8 h.1, congrArg Bytes.toU8 h.2⟩
/-- Kopis-768 `public_key` (the impls wrapper) hands back the stored `kem_pk`. -/
theorem kopis768_public_key_spec (self : kem.KemSecretKey 3#usize) :
    impls.kopis768.KemSecretKey3.public_key self
      ⦃ (kpk : kem.KemPublicKey 3#usize) =>
          kpk.pke_pk = self.kem_pk.pke_pk ∧ kpk.hash_pke_pk = self.kem_pk.hash_pke_pk ⦄ := by
  unfold impls.kopis768.KemSecretKey3.public_key
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Kopis-768: key-gen → derive public key → encapsulate matches `KemEncap` (unconditional).** -/
theorem kopis768_keygen_encap_spec_explicit (seed randomness : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 3#usize 8#usize seed
        let kpk ← impls.kopis768.KemSecretKey3.public_key ksk
        impls.kopis768.KemPublicKey3.encapsulate_deterministic kpk randomness)
      ⦃ (r : Array U8 1088#usize × kem.SharedSecret) =>
          arrayToBytes r.1 = (Kopis.Explicit.KemEncap .Kopis_768 ((arrayToBytes randomness).cast rfl)
              (Kopis.Explicit.SkToPk .Kopis_768 (skBytes seed))).2
          ∧ arrayToBytes r.2 = (Kopis.Explicit.KemEncap .Kopis_768 ((arrayToBytes randomness).cast rfl)
              (Kopis.Explicit.SkToPk .Kopis_768 (skBytes seed))).1 ⦄ := by
  let* ⟨ksk, S, hSfwd, hSvec, hSbnd, hz, hpkb, hhash,
        Am, hAfwd, hAmat, hAbnd, V, hVfwd, hVbnd, hVbytes⟩ ← expand_from_seed_spec 3#usize 8#usize seed .Kopis_768
    rfl rfl (by decide) (by decide) (by scalar_tac) (by decide)
  let* ⟨kpk, hkvec, hkhash⟩ ← kopis768_public_key_spec ksk
  have hpk3 : pkStructBytes kpk.pke_pk .Kopis_768 rfl
      = Kopis.Explicit.SkToPk .Kopis_768 (skBytes seed) := by
    rw [hkvec, skToPk_eq]; exact hpkb
  let* ⟨r, hc, hk⟩ ← kopis768_encapsulate_deterministic_spec kpk randomness
    (pkStructBytes kpk.pke_pk .Kopis_768 rfl)
    V Am (by rw [hkvec]; exact hVfwd) (by rw [hkvec]; exact hAfwd)
    (keygen_hpkvec kpk.pke_pk V .Kopis_768 rfl (by decide) (by rw [hkvec]; exact hVbytes))
    hVbnd
    (keygen_hpkmat kpk.pke_pk Am .Kopis_768 rfl (by decide) (by rw [hkvec]; exact hAmat))
    hAbnd
    (keygen_hpkh kpk.pke_pk kpk.hash_pke_pk .Kopis_768 rfl (skBytes seed) (by rw [hkhash]; exact hhash)
      (by rw [hkvec]; exact hpkb))
  have hE := congrArg (Kopis.Explicit.KemEncap .Kopis_768 ((arrayToBytes randomness).cast rfl)) hpk3
  exact ⟨hc.trans (congrArg Prod.snd hE), hk.trans (congrArg Prod.fst hE)⟩


/-- `kopis768_keygen_encap_spec_explicit`, stated against `KopisSpec.lean`. -/
theorem kopis768_keygen_encap_spec (seed randomness : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 3#usize 8#usize seed
        let kpk ← impls.kopis768.KemSecretKey3.public_key ksk
        impls.kopis768.KemPublicKey3.encapsulate_deterministic kpk randomness)
      ⦃ (r : Array U8 1088#usize × kem.SharedSecret) =>
          arrayToSpecBytes r.1 = (Kopis.KemEncap .Kopis_768 ((arrayToSpecBytes randomness).cast rfl)
              (Kopis.SkToPk .Kopis_768 (arrayToSpecBytes seed))).2
          ∧ arrayToSpecBytes r.2 = (Kopis.KemEncap .Kopis_768 ((arrayToSpecBytes randomness).cast rfl)
              (Kopis.SkToPk .Kopis_768 (arrayToSpecBytes seed))).1 ⦄ := by
  refine WP.spec_mono (kopis768_keygen_encap_spec_explicit seed randomness) fun r h => ?_
  simp only [arrayToSpecBytes_eq]
  erw [Kopis.Equiv.SkToPk_toU8_768, Kopis.Equiv.KemEncap_toU8_768]
  exact ⟨congrArg Bytes.toU8 h.1, congrArg Bytes.toU8 h.2⟩
/-- Kopis-1024 `public_key` (the impls wrapper) hands back the stored `kem_pk`. -/
theorem kopis1024_public_key_spec (self : kem.KemSecretKey 4#usize) :
    impls.kopis1024.KemSecretKey4.public_key self
      ⦃ (kpk : kem.KemPublicKey 4#usize) =>
          kpk.pke_pk = self.kem_pk.pke_pk ∧ kpk.hash_pke_pk = self.kem_pk.hash_pke_pk ⦄ := by
  unfold impls.kopis1024.KemSecretKey4.public_key
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **Kopis-1024: key-gen → derive public key → encapsulate matches `KemEncap` (unconditional).** -/
theorem kopis1024_keygen_encap_spec_explicit (seed randomness : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 4#usize 6#usize seed
        let kpk ← impls.kopis1024.KemSecretKey4.public_key ksk
        impls.kopis1024.KemPublicKey4.encapsulate_deterministic kpk randomness)
      ⦃ (r : Array U8 1472#usize × kem.SharedSecret) =>
          arrayToBytes r.1 = (Kopis.Explicit.KemEncap .Kopis_1024 ((arrayToBytes randomness).cast rfl)
              (Kopis.Explicit.SkToPk .Kopis_1024 (skBytes seed))).2
          ∧ arrayToBytes r.2 = (Kopis.Explicit.KemEncap .Kopis_1024 ((arrayToBytes randomness).cast rfl)
              (Kopis.Explicit.SkToPk .Kopis_1024 (skBytes seed))).1 ⦄ := by
  let* ⟨ksk, S, hSfwd, hSvec, hSbnd, hz, hpkb, hhash,
        Am, hAfwd, hAmat, hAbnd, V, hVfwd, hVbnd, hVbytes⟩ ← expand_from_seed_spec 4#usize 6#usize seed .Kopis_1024
    rfl rfl (by decide) (by decide) (by scalar_tac) (by decide)
  let* ⟨kpk, hkvec, hkhash⟩ ← kopis1024_public_key_spec ksk
  have hpk3 : pkStructBytes kpk.pke_pk .Kopis_1024 rfl
      = Kopis.Explicit.SkToPk .Kopis_1024 (skBytes seed) := by
    rw [hkvec, skToPk_eq]; exact hpkb
  let* ⟨r, hc, hk⟩ ← kopis1024_encapsulate_deterministic_spec kpk randomness
    (pkStructBytes kpk.pke_pk .Kopis_1024 rfl)
    V Am (by rw [hkvec]; exact hVfwd) (by rw [hkvec]; exact hAfwd)
    (keygen_hpkvec kpk.pke_pk V .Kopis_1024 rfl (by decide) (by rw [hkvec]; exact hVbytes))
    hVbnd
    (keygen_hpkmat kpk.pke_pk Am .Kopis_1024 rfl (by decide) (by rw [hkvec]; exact hAmat))
    hAbnd
    (keygen_hpkh kpk.pke_pk kpk.hash_pke_pk .Kopis_1024 rfl (skBytes seed) (by rw [hkhash]; exact hhash)
      (by rw [hkvec]; exact hpkb))
  have hE := congrArg (Kopis.Explicit.KemEncap .Kopis_1024 ((arrayToBytes randomness).cast rfl)) hpk3
  exact ⟨hc.trans (congrArg Prod.snd hE), hk.trans (congrArg Prod.fst hE)⟩


/-- `kopis1024_keygen_encap_spec_explicit`, stated against `KopisSpec.lean`. -/
theorem kopis1024_keygen_encap_spec (seed randomness : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 4#usize 6#usize seed
        let kpk ← impls.kopis1024.KemSecretKey4.public_key ksk
        impls.kopis1024.KemPublicKey4.encapsulate_deterministic kpk randomness)
      ⦃ (r : Array U8 1472#usize × kem.SharedSecret) =>
          arrayToSpecBytes r.1 = (Kopis.KemEncap .Kopis_1024 ((arrayToSpecBytes randomness).cast rfl)
              (Kopis.SkToPk .Kopis_1024 (arrayToSpecBytes seed))).2
          ∧ arrayToSpecBytes r.2 = (Kopis.KemEncap .Kopis_1024 ((arrayToSpecBytes randomness).cast rfl)
              (Kopis.SkToPk .Kopis_1024 (arrayToSpecBytes seed))).1 ⦄ := by
  refine WP.spec_mono (kopis1024_keygen_encap_spec_explicit seed randomness) fun r h => ?_
  simp only [arrayToSpecBytes_eq]
  erw [Kopis.Equiv.SkToPk_toU8_1024, Kopis.Equiv.KemEncap_toU8_1024]
  exact ⟨congrArg Bytes.toU8 h.1, congrArg Bytes.toU8 h.2⟩
/-! ## Discharge lemmas for the audit surface

`TopLevelTheoremsSerial.lean` states its theorems and hands each straight back to a lemma; these
are the ones it hands back to that have no other home. -/

/-- **A `⦃ … ⦄` triple means the computation succeeds and its result satisfies the
postcondition.** -/
theorem triple_means_success {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ p ⦄) :
    ∃ v, x = ok v ∧ p v :=
  WP.spec_imp_exists h

/-- **Kopis-512: key generation, then the public serialization entry point, matches the spec's
`pk`.**  `to_bytes` allocates its own buffer, so there is no
length hypothesis. -/
theorem kopis512_keygen_to_bytes_spec_explicit (seed : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 2#usize 10#usize seed
        let kpk ← impls.kopis512.KemSecretKey2.public_key ksk
        impls.kopis512.KemPublicKey2.to_bytes kpk)
      ⦃ (r : Array U8 672#usize) =>
          (arrayToBytes r).toList
            = (Kopis.Explicit.ExpandSecretKey .Kopis_512 (arrayToBytes seed)).2.2.1.toList ⦄ := by
  apply WP.spec_bind (expand_from_seed_spec 2#usize 10#usize seed .Kopis_512 rfl rfl
    (by decide) (by decide) (by scalar_tac) (by decide) (by decide))
  rintro ksk ⟨_, _, hpkb, _, _, _⟩
  unfold impls.kopis512.KemSecretKey2.public_key
  rw [bind_ok]
  apply WP.spec_mono (kopis512_to_bytes_spec ksk.kem_pk)
  rintro r hbytes
  have hmat : (arrayToBytes ksk.kem_pk.pke_pk.matrix_seed).toList
      = (matSeedBytes ksk.kem_pk.pke_pk).toList := by
    simp only [matSeedBytes, Vector.toList_cast]
  rw [hbytes, hmat, ← pkStructBytes_toList _ .Kopis_512 rfl, hpkb, skBytes, Vector.cast_rfl]


/-- `kopis512_keygen_to_bytes_spec_explicit`, stated against `KopisSpec.lean`. -/
theorem kopis512_keygen_to_bytes_spec (seed : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 2#usize 10#usize seed
        let kpk ← impls.kopis512.KemSecretKey2.public_key ksk
        impls.kopis512.KemPublicKey2.to_bytes kpk)
      ⦃ (r : Array U8 672#usize) =>
          (arrayToSpecBytes r).toList
            = (Kopis.ExpandSecretKey .Kopis_512 (arrayToSpecBytes seed)).2.2.1.toList ⦄ := by
  refine WP.spec_mono (kopis512_keygen_to_bytes_spec_explicit seed) fun r h => ?_
  simp only [arrayToSpecBytes_eq]
  erw [Kopis.Equiv.ExpandSecretKey_toU8_512]
  rw [Kopis.Equiv.toU8_toList, h]; exact (Kopis.Equiv.toU8_toList _).symm
/-- **Kopis-768: key generation, then the public serialization entry point, matches the spec's
`pk`.**  `to_bytes` allocates its own buffer, so there is no
length hypothesis. -/
theorem kopis768_keygen_to_bytes_spec_explicit (seed : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 3#usize 8#usize seed
        let kpk ← impls.kopis768.KemSecretKey3.public_key ksk
        impls.kopis768.KemPublicKey3.to_bytes kpk)
      ⦃ (r : Array U8 992#usize) =>
          (arrayToBytes r).toList
            = (Kopis.Explicit.ExpandSecretKey .Kopis_768 (arrayToBytes seed)).2.2.1.toList ⦄ := by
  apply WP.spec_bind (expand_from_seed_spec 3#usize 8#usize seed .Kopis_768 rfl rfl
    (by decide) (by decide) (by scalar_tac) (by decide) (by decide))
  rintro ksk ⟨_, _, hpkb, _, _, _⟩
  unfold impls.kopis768.KemSecretKey3.public_key
  rw [bind_ok]
  apply WP.spec_mono (kopis768_to_bytes_spec ksk.kem_pk)
  rintro r hbytes
  have hmat : (arrayToBytes ksk.kem_pk.pke_pk.matrix_seed).toList
      = (matSeedBytes ksk.kem_pk.pke_pk).toList := by
    simp only [matSeedBytes, Vector.toList_cast]
  rw [hbytes, hmat, ← pkStructBytes_toList _ .Kopis_768 rfl, hpkb, skBytes, Vector.cast_rfl]


/-- `kopis768_keygen_to_bytes_spec_explicit`, stated against `KopisSpec.lean`. -/
theorem kopis768_keygen_to_bytes_spec (seed : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 3#usize 8#usize seed
        let kpk ← impls.kopis768.KemSecretKey3.public_key ksk
        impls.kopis768.KemPublicKey3.to_bytes kpk)
      ⦃ (r : Array U8 992#usize) =>
          (arrayToSpecBytes r).toList
            = (Kopis.ExpandSecretKey .Kopis_768 (arrayToSpecBytes seed)).2.2.1.toList ⦄ := by
  refine WP.spec_mono (kopis768_keygen_to_bytes_spec_explicit seed) fun r h => ?_
  simp only [arrayToSpecBytes_eq]
  erw [Kopis.Equiv.ExpandSecretKey_toU8_768]
  rw [Kopis.Equiv.toU8_toList, h]; exact (Kopis.Equiv.toU8_toList _).symm
/-- **Kopis-1024: key generation, then the public serialization entry point, matches the spec's
`pk`.**  `to_bytes` allocates its own buffer, so there is no
length hypothesis. -/
theorem kopis1024_keygen_to_bytes_spec_explicit (seed : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 4#usize 6#usize seed
        let kpk ← impls.kopis1024.KemSecretKey4.public_key ksk
        impls.kopis1024.KemPublicKey4.to_bytes kpk)
      ⦃ (r : Array U8 1312#usize) =>
          (arrayToBytes r).toList
            = (Kopis.Explicit.ExpandSecretKey .Kopis_1024 (arrayToBytes seed)).2.2.1.toList ⦄ := by
  apply WP.spec_bind (expand_from_seed_spec 4#usize 6#usize seed .Kopis_1024 rfl rfl
    (by decide) (by decide) (by scalar_tac) (by decide) (by decide))
  rintro ksk ⟨_, _, hpkb, _, _, _⟩
  unfold impls.kopis1024.KemSecretKey4.public_key
  rw [bind_ok]
  apply WP.spec_mono (kopis1024_to_bytes_spec ksk.kem_pk)
  rintro r hbytes
  have hmat : (arrayToBytes ksk.kem_pk.pke_pk.matrix_seed).toList
      = (matSeedBytes ksk.kem_pk.pke_pk).toList := by
    simp only [matSeedBytes, Vector.toList_cast]
  rw [hbytes, hmat, ← pkStructBytes_toList _ .Kopis_1024 rfl, hpkb, skBytes, Vector.cast_rfl]



/-- `kopis1024_keygen_to_bytes_spec_explicit`, stated against `KopisSpec.lean`. -/
theorem kopis1024_keygen_to_bytes_spec (seed : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 4#usize 6#usize seed
        let kpk ← impls.kopis1024.KemSecretKey4.public_key ksk
        impls.kopis1024.KemPublicKey4.to_bytes kpk)
      ⦃ (r : Array U8 1312#usize) =>
          (arrayToSpecBytes r).toList
            = (Kopis.ExpandSecretKey .Kopis_1024 (arrayToSpecBytes seed)).2.2.1.toList ⦄ := by
  refine WP.spec_mono (kopis1024_keygen_to_bytes_spec_explicit seed) fun r h => ?_
  simp only [arrayToSpecBytes_eq]
  erw [Kopis.Equiv.ExpandSecretKey_toU8_1024]
  rw [Kopis.Equiv.toU8_toList, h]; exact (Kopis.Equiv.toU8_toList _).symm
/-- **Kopis-512: key generation then `as_bytes()` returns the seed it was handed.** -/
theorem kopis512_sk_from_bytes_to_bytes_spec (seed : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 2#usize 10#usize seed
        kem.KemSecretKey.as_bytes ksk)
      ⦃ (r : Array U8 32#usize) => arrayToSpecBytes r = arrayToSpecBytes seed ⦄ :=
  WP.spec_mono (expand_from_seed_then_seed 2#usize 10#usize seed .Kopis_512 rfl rfl (by decide) (by decide)
    (by scalar_tac) (by decide) (by decide))
    fun r h => by rw [arrayToSpecBytes_eq, arrayToSpecBytes_eq, h]

/-- **Kopis-768: key generation then `as_bytes()` returns the seed it was handed.** -/
theorem kopis768_sk_from_bytes_to_bytes_spec (seed : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 3#usize 8#usize seed
        kem.KemSecretKey.as_bytes ksk)
      ⦃ (r : Array U8 32#usize) => arrayToSpecBytes r = arrayToSpecBytes seed ⦄ :=
  WP.spec_mono (expand_from_seed_then_seed 3#usize 8#usize seed .Kopis_768 rfl rfl (by decide) (by decide)
    (by scalar_tac) (by decide) (by decide))
    fun r h => by rw [arrayToSpecBytes_eq, arrayToSpecBytes_eq, h]

/-- **Kopis-1024: key generation then `as_bytes()` returns the seed it was handed.** -/
theorem kopis1024_sk_from_bytes_to_bytes_spec (seed : Array U8 32#usize) :
    (do let ksk ← kem.KemSecretKey.expand_from_seed 4#usize 6#usize seed
        kem.KemSecretKey.as_bytes ksk)
      ⦃ (r : Array U8 32#usize) => arrayToSpecBytes r = arrayToSpecBytes seed ⦄ :=
  WP.spec_mono (expand_from_seed_then_seed 4#usize 6#usize seed .Kopis_1024 rfl rfl (by decide) (by decide)
    (by scalar_tac) (by decide) (by decide))
    fun r h => by rw [arrayToSpecBytes_eq, arrayToSpecBytes_eq, h]

end Kopis.Properties
