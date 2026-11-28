import Proofs.Properties.KeyGenCapstone
import Proofs.Properties.SubtleModel
open Aeneas Aeneas.Std Result RustKopisSerial
open Kopis.TurboSHAKE (turboSHAKE256)
open Kopis (DOMSEP_PKHASH)
namespace Kopis.Properties
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-! ## `KemPublicKey` equality

The derived `PartialEq` compares the matrix seed, the vector bytes and the stored hash, and
skips the NTT-domain fields, which differ between a key-gen key and a parsed one. So `==`
agrees with byte equality as long as the stored hash is the hash of the bytes (`HashOk`),
which both constructors establish. -/

/-! ### Rust array equality is `decide (· = ·)` -/

theorem allM_zip_eq {T : Type} [DecidableEq T] :
    ∀ (l1 l2 : List T), l1.length = l2.length →
      List.allM (fun (p : T × T) => (ok (decide (p.1 = p.2)) : Result Bool))
        (List.zip l1 l2) = ok (decide (l1 = l2))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, List.allM_cons]
    by_cases hxy : x = y
    · simp [hxy, allM_zip_eq xs ys hl]
    · simp [hxy]; rfl

/-- `PartialEqArray.eq` is `decide (a = b)`, given an element `ne` that is `decide (x ≠ y)`. -/
theorem array_eq_ok {T : Type} [DecidableEq T] {N : Usize} (inst : core.cmp.PartialEq T T)
    (h : ∀ x y, inst.ne x y = ok (decide (x ≠ y))) (a b : Array T N) :
    core.array.equality.PartialEqArray.eq inst a b = ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  rw [ite_eq_left (by simp)]
  have hab : decide (a = b) = decide (a.val = b.val) :=
    decide_eq_decide.mpr (Array.eq_iff a b)
  rw [hab, ← allM_zip_eq a.val b.val (by simp)]
  congr 1; funext ⟨x, y⟩; simp [h]

theorem u8_ne_ok (x y : U8) : core.cmp.PartialEqU8.ne x y = ok (decide (x ≠ y)) := by simp

theorem array_ne_ok {T : Type} [DecidableEq T] {N : Usize} (inst : core.cmp.PartialEq T T)
    (h : ∀ x y, inst.ne x y = ok (decide (x ≠ y))) (a b : Array T N) :
    (Array.Insts.CoreCmpPartialEqArray N inst).ne a b = ok (decide (a ≠ b)) := by
  simp [array_eq_ok inst h]

/-! ### Byte-level injectivity -/

theorem arrayToBytes_inj {n : Usize} (a b : Array U8 n) : arrayToBytes a = arrayToBytes b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h2 := congrArg Vector.toList h
  rw [arrayToBytes_toList, arrayToBytes_toList] at h2
  exact (Array.eq_iff a b).mpr (List.map_injective_iff.mpr u8_bv_injective h2)

theorem arrayToSpecBytes_iff {n : Usize} (a b : Array U8 n) :
    arrayToSpecBytes a = arrayToSpecBytes b ↔ (arrayToBytes a).toList = (arrayToBytes b).toList := by
  rw [Vector.toList_inj, arrayToBytes_inj, arrayToSpecBytes_eq, arrayToSpecBytes_eq]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h2 := congrArg Bytes.ofU8 h
  simp only [Bytes.ofU8, Bytes.toU8, Vector.map_map] at h2
  rw [← arrayToBytes_inj]
  simpa [Function.comp_def] using h2

/-- `vecBytesFlat` determines the rows of `vec_bytes`. -/
theorem vecBytesFlat_inj {L : Usize} (p q : pke.PkePublicKey L) :
    vecBytesFlat p = vecBytesFlat q ↔ p.vec_bytes = q.vec_bytes := by
  refine ⟨fun h => ?_, fun h => by simp only [vecBytesFlat, h]⟩
  have hrow : ∀ i, i < L.val → p.vec_bytes.val[i]! = q.vec_bytes.val[i]! := by
    intro i hi
    have hw := vecBytesFlat_window p i hi
    rw [h, vecBytesFlat_window q i hi] at hw
    exact (Array.eq_iff _ _).mpr (List.map_injective_iff.mpr u8_bv_injective hw.symm)
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < L.val := by simpa using h1
  rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, hrow i hi]

/-! ### `==` on well-hashed keys is byte equality -/

/-- The stored hash is the hash of the key's serialization. -/
def HashOk {L : Usize} (kpk : kem.KemPublicKey L) : Prop :=
  arrayToBytes kpk.hash_pke_pk
    = turboSHAKE256 (Vector.append (vecBytesFlat kpk.pke_pk) (matSeedBytes kpk.pke_pk))
        DOMSEP_PKHASH.toBitVec 32

theorem kem_pk_eq_ok {L : Usize} (x y : kem.KemPublicKey L) (hx : HashOk x) (hy : HashOk y) :
    kem.KemPublicKey.Insts.CoreCmpPartialEqKemPublicKey.eq x y
      = ok (decide ((vecBytesFlat x.pke_pk).toList ++ (arrayToBytes x.pke_pk.matrix_seed).toList
          = (vecBytesFlat y.pke_pk).toList ++ (arrayToBytes y.pke_pk.matrix_seed).toList)) := by
  have happ : (vecBytesFlat x.pke_pk).toList ++ (arrayToBytes x.pke_pk.matrix_seed).toList
        = (vecBytesFlat y.pke_pk).toList ++ (arrayToBytes y.pke_pk.matrix_seed).toList
      ↔ x.pke_pk.vec_bytes = y.pke_pk.vec_bytes ∧ x.pke_pk.matrix_seed = y.pke_pk.matrix_seed := by
    rw [← vecBytesFlat_inj, ← arrayToBytes_inj, ← Vector.toList_inj, ← Vector.toList_inj]
    constructor
    · intro h
      exact List.append_inj h (by rw [Vector.toList_length, Vector.toList_length])
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  unfold kem.KemPublicKey.Insts.CoreCmpPartialEqKemPublicKey.eq
    pke.PkePublicKey.Insts.CoreCmpPartialEqPkePublicKey.eq
  simp only [happ]
  simp only [array_eq_ok _ u8_ne_ok, array_eq_ok _ (array_ne_ok _ u8_ne_ok), bind_ok]
  by_cases hs : x.pke_pk.matrix_seed = y.pke_pk.matrix_seed
  · by_cases hv : x.pke_pk.vec_bytes = y.pke_pk.vec_bytes
    · have hh : x.hash_pke_pk = y.hash_pke_pk := by
        rw [← arrayToBytes_inj, hx, hy]
        simp only [vecBytesFlat, matSeedBytes, hv, hs]
      simp [hs, hv, hh]
    · simp [hs, hv]
  · simp [hs]

/-! ### Both constructors are well-hashed -/

theorem expandSk_hashOk (L MU : Usize) (seed : Array U8 32#usize)
    (p : Kopis.Explicit.ParameterSet)
    (hℓ : Kopis.Explicit.ℓ p = L.val) (hμ : Kopis.Explicit.μ p = MU.val)
    (hMU : MU.val = 6 ∨ MU.val = 8 ∨ MU.val = 10)
    (hbuf : L.val * 320 + 32 ≤ 1312) (hfit : L.val * 10 * 256 ≤ Usize.max)
    (hL : L.val < 256) (hL0 : 0 < L.val) :
    expandSk L MU seed ⦃ (ksk : kem.KemSecretKey L) => HashOk ksk.kem_pk ⦄ := by
  apply WP.spec_mono (expandSk_spec L MU seed p hℓ hμ hMU hbuf hfit hL hL0)
  rintro ksk ⟨_, _, hpkb, hhash, _⟩
  rw [HashOk, keygen_hpkh ksk.kem_pk.pke_pk ksk.kem_pk.hash_pke_pk p hℓ (skBytes seed) hhash hpkb]
  exact turboSHAKE256_congr _ _ _ _ (by rw [pkStructBytes_toList, ← bappend_toList])

theorem from_bytes_inner_hashOk {L : Usize} (b : Slice U8)
    (hb : b.length = 320 * L.val + 32) (hf : L.val * 10 * 256 ≤ Usize.max)
    (hsq : L.val * L.val + 4 ≤ Usize.max) :
    kem.KemPublicKey.from_bytes_inner L b ⦃ (kpk : kem.KemPublicKey L) => HashOk kpk ⦄ :=
  WP.spec_mono (from_bytes_inner_bytes_spec b hb hf hsq) fun _ h => h.2

/-! ### Through the public entry points -/

/-- Given two well-hashed keys, `==` holds exactly when `to_bytes` agrees. -/
theorem pk_eq_iff_bytes_eq_of_hashOk {L N : Usize}
    (toBytes : kem.KemPublicKey L → Result (Array U8 N))
    (htb : ∀ kpk, toBytes kpk
      ⦃ (r : Array U8 N) => (arrayToBytes r).toList
          = (vecBytesFlat kpk.pke_pk).toList ++ (arrayToBytes kpk.pke_pk.matrix_seed).toList ⦄)
    (mx my : Result (kem.KemPublicKey L))
    (hx : mx ⦃ (x : kem.KemPublicKey L) => HashOk x ⦄)
    (hy : my ⦃ (y : kem.KemPublicKey L) => HashOk y ⦄) :
    (do let x ← mx
        let y ← my
        let e ← kem.KemPublicKey.Insts.CoreCmpPartialEqKemPublicKey.eq x y
        let xb ← toBytes x
        let yb ← toBytes y
        ok (e, xb, yb))
      ⦃ (e : Bool) (xb : Array U8 N) (yb : Array U8 N) =>
          (e = true ↔ arrayToSpecBytes xb = arrayToSpecBytes yb) ⦄ := by
  apply WP.spec_bind hx; intro x hx
  apply WP.spec_bind hy; intro y hy
  rw [kem_pk_eq_ok x y hx hy, bind_ok]
  apply WP.spec_bind (htb x); intro xb hxb
  apply WP.spec_bind (htb y); intro yb hyb
  refine (WP.spec_ok _).mpr ?_
  show decide _ = true ↔ _
  rw [decide_eq_true_iff, arrayToSpecBytes_iff, hxb, hyb]

/-- `mx` computes a public key in one of the two ways a caller can: key generation then
`public_key` (`kg`), or parsing (`fb`). -/
inductive IsPk {L N : Usize} (kg : Array U8 32#usize → Result (kem.KemPublicKey L))
    (fb : Array U8 N → Result (kem.KemPublicKey L)) : Result (kem.KemPublicKey L) → Prop
  | keygen (sk : Array U8 32#usize) : IsPk kg fb (kg sk)
  | fromBytes (pk_bytes : Array U8 N) : IsPk kg fb (fb pk_bytes)

/-- Kopis-512 key generation, then `public_key`. -/
noncomputable def kopis512_keygen_pk (sk : Array U8 32#usize) :
    Result (kem.KemPublicKey 2#usize) := do
  let ksk ← expandSk 2#usize 10#usize sk
  impls.kopis512.KemSecretKey2.public_key ksk

/-- Kopis-512: a key from either source is well-hashed. -/
theorem kopis512_isPk_hashOk {mx : Result (kem.KemPublicKey 2#usize)}
    (h : IsPk kopis512_keygen_pk impls.kopis512.KemPublicKey2.from_bytes mx) :
    mx ⦃ (kpk : kem.KemPublicKey 2#usize) => HashOk kpk ⦄ := by
  cases h with
  | keygen sk =>
    unfold kopis512_keygen_pk
    apply WP.spec_bind (expandSk_hashOk 2#usize 10#usize sk .Kopis_512 rfl rfl
      (by decide) (by decide) (by scalar_tac) (by decide) (by decide))
    intro ksk h
    unfold impls.kopis512.KemSecretKey2.public_key
    exact (WP.spec_ok _).mpr h
  | fromBytes b =>
    unfold impls.kopis512.KemPublicKey2.from_bytes
    rw [show (lift b.to_slice : Result (Slice U8)) = ok (Array.to_slice b) from rfl, bind_ok]
    exact from_bytes_inner_hashOk (L := 2#usize) (Array.to_slice b)
      (by simp only [Slice.length, Array.val_to_slice]; exact b.property)
      (by scalar_tac) (by scalar_tac)

/-- **Kopis-512: `==` on public keys from key generation or parsing is equality of their
serializations.**  `mk` is any way of naming such keys. -/
theorem kopis512_pk_eq_iff_bytes_eq {Src : Type} (mk : Src → Result (kem.KemPublicKey 2#usize))
    (hmk : ∀ src, IsPk kopis512_keygen_pk impls.kopis512.KemPublicKey2.from_bytes (mk src))
    (a b : Src) :
    (do let x ← mk a
        let y ← mk b
        let e ← kem.KemPublicKey.Insts.CoreCmpPartialEqKemPublicKey.eq x y
        let xb ← impls.kopis512.KemPublicKey2.to_bytes x
        let yb ← impls.kopis512.KemPublicKey2.to_bytes y
        ok (e, xb, yb))
      ⦃ (e : Bool) (xb : Array U8 672#usize) (yb : Array U8 672#usize) =>
          (e = true ↔ arrayToSpecBytes xb = arrayToSpecBytes yb) ⦄ :=
  pk_eq_iff_bytes_eq_of_hashOk _ kopis512_to_bytes_spec _ _
    (kopis512_isPk_hashOk (hmk a)) (kopis512_isPk_hashOk (hmk b))

/-- Kopis-768 key generation, then `public_key`. -/
noncomputable def kopis768_keygen_pk (sk : Array U8 32#usize) :
    Result (kem.KemPublicKey 3#usize) := do
  let ksk ← expandSk 3#usize 8#usize sk
  impls.kopis768.KemSecretKey3.public_key ksk

/-- Kopis-768: a key from either source is well-hashed. -/
theorem kopis768_isPk_hashOk {mx : Result (kem.KemPublicKey 3#usize)}
    (h : IsPk kopis768_keygen_pk impls.kopis768.KemPublicKey3.from_bytes mx) :
    mx ⦃ (kpk : kem.KemPublicKey 3#usize) => HashOk kpk ⦄ := by
  cases h with
  | keygen sk =>
    unfold kopis768_keygen_pk
    apply WP.spec_bind (expandSk_hashOk 3#usize 8#usize sk .Kopis_768 rfl rfl
      (by decide) (by decide) (by scalar_tac) (by decide) (by decide))
    intro ksk h
    unfold impls.kopis768.KemSecretKey3.public_key
    exact (WP.spec_ok _).mpr h
  | fromBytes b =>
    unfold impls.kopis768.KemPublicKey3.from_bytes
    rw [show (lift b.to_slice : Result (Slice U8)) = ok (Array.to_slice b) from rfl, bind_ok]
    exact from_bytes_inner_hashOk (L := 3#usize) (Array.to_slice b)
      (by simp only [Slice.length, Array.val_to_slice]; exact b.property)
      (by scalar_tac) (by scalar_tac)

/-- **Kopis-768: `==` on public keys from key generation or parsing is equality of their
serializations.**  `mk` is any way of naming such keys. -/
theorem kopis768_pk_eq_iff_bytes_eq {Src : Type} (mk : Src → Result (kem.KemPublicKey 3#usize))
    (hmk : ∀ src, IsPk kopis768_keygen_pk impls.kopis768.KemPublicKey3.from_bytes (mk src))
    (a b : Src) :
    (do let x ← mk a
        let y ← mk b
        let e ← kem.KemPublicKey.Insts.CoreCmpPartialEqKemPublicKey.eq x y
        let xb ← impls.kopis768.KemPublicKey3.to_bytes x
        let yb ← impls.kopis768.KemPublicKey3.to_bytes y
        ok (e, xb, yb))
      ⦃ (e : Bool) (xb : Array U8 992#usize) (yb : Array U8 992#usize) =>
          (e = true ↔ arrayToSpecBytes xb = arrayToSpecBytes yb) ⦄ :=
  pk_eq_iff_bytes_eq_of_hashOk _ kopis768_to_bytes_spec _ _
    (kopis768_isPk_hashOk (hmk a)) (kopis768_isPk_hashOk (hmk b))

/-- Kopis-1024 key generation, then `public_key`. -/
noncomputable def kopis1024_keygen_pk (sk : Array U8 32#usize) :
    Result (kem.KemPublicKey 4#usize) := do
  let ksk ← expandSk 4#usize 6#usize sk
  impls.kopis1024.KemSecretKey4.public_key ksk

/-- Kopis-1024: a key from either source is well-hashed. -/
theorem kopis1024_isPk_hashOk {mx : Result (kem.KemPublicKey 4#usize)}
    (h : IsPk kopis1024_keygen_pk impls.kopis1024.KemPublicKey4.from_bytes mx) :
    mx ⦃ (kpk : kem.KemPublicKey 4#usize) => HashOk kpk ⦄ := by
  cases h with
  | keygen sk =>
    unfold kopis1024_keygen_pk
    apply WP.spec_bind (expandSk_hashOk 4#usize 6#usize sk .Kopis_1024 rfl rfl
      (by decide) (by decide) (by scalar_tac) (by decide) (by decide))
    intro ksk h
    unfold impls.kopis1024.KemSecretKey4.public_key
    exact (WP.spec_ok _).mpr h
  | fromBytes b =>
    unfold impls.kopis1024.KemPublicKey4.from_bytes
    rw [show (lift b.to_slice : Result (Slice U8)) = ok (Array.to_slice b) from rfl, bind_ok]
    exact from_bytes_inner_hashOk (L := 4#usize) (Array.to_slice b)
      (by simp only [Slice.length, Array.val_to_slice]; exact b.property)
      (by scalar_tac) (by scalar_tac)

/-- **Kopis-1024: `==` on public keys from key generation or parsing is equality of their
serializations.**  `mk` is any way of naming such keys. -/
theorem kopis1024_pk_eq_iff_bytes_eq {Src : Type} (mk : Src → Result (kem.KemPublicKey 4#usize))
    (hmk : ∀ src, IsPk kopis1024_keygen_pk impls.kopis1024.KemPublicKey4.from_bytes (mk src))
    (a b : Src) :
    (do let x ← mk a
        let y ← mk b
        let e ← kem.KemPublicKey.Insts.CoreCmpPartialEqKemPublicKey.eq x y
        let xb ← impls.kopis1024.KemPublicKey4.to_bytes x
        let yb ← impls.kopis1024.KemPublicKey4.to_bytes y
        ok (e, xb, yb))
      ⦃ (e : Bool) (xb : Array U8 1312#usize) (yb : Array U8 1312#usize) =>
          (e = true ↔ arrayToSpecBytes xb = arrayToSpecBytes yb) ⦄ :=
  pk_eq_iff_bytes_eq_of_hashOk _ kopis1024_to_bytes_spec _ _
    (kopis1024_isPk_hashOk (hmk a)) (kopis1024_isPk_hashOk (hmk b))

end Kopis.Properties
