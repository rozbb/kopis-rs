/-
  # Proofs/Avx2/NttMulLane.lean — what `pointwise_mul_acc` actually computes.

  The AVX2 `pointwise_mul_acc` does **not** compute the same function as the portable loop it
  sits next to, and it is not meant to.  The portable branch multiplies whole `i32`s into an
  `i64`; the vector branch reads the same arrays as 512 `i16` and 512 `i32` and computes

      acc32[t] += lhs16[t] · rhs16[t]      for every t < 512

  with no carry between the two halves of an `i64`.  That is the two-prime CRT representation:
  each `i32` holds one residue mod `q₁` and one mod `q₂`, and the two are multiplied
  independently, which is why the serial spec cannot be transferred.

  This file proves the statement above.  The interesting step is the middle: `vpmullw` and
  `vpmulhw` give the low and high halves of each 16×16 product, and the `vpunpck`/`vperm2i128`
  pair rejoins them into 32-bit products *in coefficient order*.
-/
import Proofs.Avx2.Transpose

open Aeneas Aeneas.Std Result
open RustKopisAvx2
open RustKopisAvx2.backend.avx2.intrinsics

namespace Kopis.Avx2

set_option maxHeartbeats 2000000

/-! ## Reading the arrays

Both operand and accumulator are flat now — `NttElem` is `[i16; 512]` and the accumulator
`[i32; 512]`, the two residue blocks being the two halves — so these are plain element reads.
They were a *reinterpretation* while the buffers were `[i32; 256]` and `[i64; 256]`, and the
names are kept because the rest of the NTT proof reads the arrays through them. -/

/-- Element `t` of an `NttElem`, as bits. -/
def i16View (a : Array I16 512#usize) (t : ℕ) : BitVec 16 := (a.val[t]!).bv

/-- Element `t` of the accumulator, as bits. -/
def i32View (a : Array I32 512#usize) (t : ℕ) : BitVec 32 := (a.val[t]!).bv

/-- The 32-bit signed product of the two `i16` lanes at position `t`. -/
def prod32 (lhs rhs : Array I16 512#usize) (t : ℕ) : BitVec 32 :=
  (i16View lhs t).signExtend 32 * (i16View rhs t).signExtend 32

/-! ## Rejoining the halves of a 16×16 product

`vpmullw` keeps the low 16 bits and `vpmulhw` the high 16; `vpunpcklwd` puts them back together
in the order `hi ++ lo`, which is the 32-bit product. -/

private theorem join_prod (a b : BitVec 16) :
    BitVec.extractLsb' 16 16 (a.signExtend 32 * b.signExtend 32) ++ (a * b)
      = a.signExtend 32 * b.signExtend 32 := by
  have hs (y : BitVec 16) : (y.signExtend 32).setWidth 16 = y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_signExtend, hi]; omega
  generalize hp : a.signExtend 32 * b.signExtend 32 = p
  have hlo : a * b = p.setWidth 16 := by rw [← hp, BitVec.setWidth_mul _ _ (by omega), hs, hs]
  rw [hlo]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  by_cases h : i < 16
  · simp [h]
  · simp [h, hi, show i - 16 < 16 by omega, show 16 + (i - 16) = i by omega]

/-- The first output vector holds the 32-bit products of `i16` lanes `0 … 8`. -/
theorem prod_lane_first (l r : BitVec 256) (k : ℕ) (hk : k < 8) :
    laneOf 32 (Model.permute2x128Si256 0x20#32
        (Model.unpackloEpi16 (Model.mulloEpi16 l r) (Model.mulhiEpi16 l r))
        (Model.unpackhiEpi16 (Model.mulloEpi16 l r) (Model.mulhiEpi16 l r))) k
      = (laneOf 16 l k).signExtend 32 * (laneOf 16 r k).signExtend 32 := by
  rw [lane32_eq_lane16]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 from by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    · norm_num [lane16_perm2x128_20, lane16_unpackloEpi16, lane16_unpackhiEpi16,
        Model.mulloEpi16, Model.mulhiEpi16, laneOf_ofLanes16]
      rw [join_prod]

/-- The second output vector holds the products of `i16` lanes `8 … 16`. -/
theorem prod_lane_second (l r : BitVec 256) (k : ℕ) (hk : k < 8) :
    laneOf 32 (Model.permute2x128Si256 0x31#32
        (Model.unpackloEpi16 (Model.mulloEpi16 l r) (Model.mulhiEpi16 l r))
        (Model.unpackhiEpi16 (Model.mulloEpi16 l r) (Model.mulhiEpi16 l r))) k
      = (laneOf 16 l (8 + k)).signExtend 32 * (laneOf 16 r (8 + k)).signExtend 32 := by
  rw [lane32_eq_lane16]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 from by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    · norm_num [lane16_perm2x128_31, lane16_unpackloEpi16, lane16_unpackhiEpi16,
        Model.mulloEpi16, Model.mulhiEpi16, laneOf_ofLanes16]
      rw [join_prod]

/-! ## The loads and stores, at vector granularity -/

/-- The eight `i32` at `i32`-index `8i`, as a 256-bit word. -/
def accVec (a : Array I32 512#usize) (i : ℕ) : BitVec 256 := ofLanes32 fun k => i32View a (8 * i + k)

theorem load_i16_view (a : Array I16 512#usize) (i : Usize) (hi : i.val < 32) :
    ∃ c, load_i16 a i = ok c ∧ ∀ k < 16, lane16 c k = i16View a (16 * i.val + k) :=
  load_i16_spec a i (by scalar_tac)

theorem load_i32_view (a : Array I32 512#usize) (i : Usize) (hi : i.val < 64) :
    ∃ c, load_i32 a i = ok c ∧ bits c = accVec a i.val := by
  obtain ⟨c, hc, h⟩ := load_i32_spec a i (by scalar_tac)
  exact ⟨c, hc, eq_of_lane32_bv fun k hk => by
    rw [accVec, laneOf_ofLanes32 _ hk]; exact h k hk⟩

theorem store_i32_view (a : Array I32 512#usize) (i : Usize) (v : Vec256) (hi : i.val < 64) :
    ∃ a', store_i32 a i v = ok a' ∧ ∀ t < 512,
      i32View a' t =
        if 8 * i.val ≤ t ∧ t < 8 * i.val + 8 then laneOf 32 (bits v) (t - 8 * i.val)
        else i32View a t := by
  obtain ⟨d, hd, h⟩ := store_i32_spec a i v (by scalar_tac)
  refine ⟨d, hd, fun t ht => ?_⟩
  rw [i32View, h t (by scalar_tac)]
  by_cases hin : 8 * i.val ≤ t ∧ t < 8 * i.val + 8
  · rw [ite_eq_left hin, ite_eq_left hin, lane32]
  · rw [ite_eq_right hin, ite_eq_right hin, i32View]

/-! ## The two loops -/

/-- The inner loop: sixteen vectors of one block, each sixteen `i16` products. -/
theorem pointwise_mul_acc_loop0_loop0_spec (iter : core.ops.range.Range Usize)
    (acc : Array I32 512#usize) (lhs rhs : Array I16 512#usize) (block : Usize)
    (hblock : block.val < 2) (hend : iter.«end».val = 16) :
    backend.avx2.ntt.pointwise_mul_acc_loop0_loop0 iter acc lhs rhs block
      ⦃ (r : Array I32 512#usize) => ∀ t < 512,
          i32View r t =
            if 256 * block.val + 16 * iter.start.val ≤ t ∧ t < 256 * block.val + 256
            then i32View acc t + prod32 lhs rhs t else i32View acc t ⦄ := by
  unfold backend.avx2.ntt.pointwise_mul_acc_loop0_loop0
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ o, iter1, ho, hstart', hend' ⟩ ← core.iter.range.IteratorRange.next_Usize_some_spec
    rw [ho]; simp only
    step*
    obtain ⟨lv, hlv, hlvb⟩ := load_i16_view lhs i2 (by scalar_tac)
    rw [hlv, bind_ok]
    step*
    obtain ⟨rv, hrv, hrvb⟩ := load_i16_view rhs i3 (by scalar_tac)
    rw [hrv, bind_ok]
    obtain ⟨lov, hlo, hlob⟩ := mullo_epi16_model lv rv
    rw [hlo, bind_ok]
    obtain ⟨hiv, hhi, hhib⟩ := mulhi_epi16_model lv rv
    rw [hhi, bind_ok]
    obtain ⟨p0, hp0, hp0b⟩ := unpacklo_epi16_model lov hiv
    rw [hp0, bind_ok]
    obtain ⟨p1, hp1, hp1b⟩ := unpackhi_epi16_model lov hiv
    rw [hp1, bind_ok]
    obtain ⟨fst, hfst, hfstb⟩ := permute2x128_si256_model 32#i32 p0 p1
    rw [hfst, bind_ok]
    obtain ⟨snd, hsnd, hsndb⟩ := permute2x128_si256_model 49#i32 p0 p1
    rw [hsnd, bind_ok]
    step*
    obtain ⟨vv, hv, hvb⟩ := load_i32_view acc a0 (by scalar_tac)
    rw [hv, bind_ok]
    obtain ⟨v1, hv1, hv1b⟩ := add_epi32_model vv fst
    rw [hv1, bind_ok]
    obtain ⟨acc1, hacc1, hacc1b⟩ := store_i32_view acc a0 v1 (by scalar_tac)
    rw [hacc1, bind_ok]
    obtain ⟨v2, hv2, hv2b⟩ := load_i32_view acc1 a1 (by scalar_tac)
    rw [hv2, bind_ok]
    obtain ⟨v3, hv3, hv3b⟩ := add_epi32_model v2 snd
    rw [hv3, bind_ok]
    obtain ⟨acc2, hacc2, hacc2b⟩ := store_i32_view acc1 a1 v3 (by scalar_tac)
    rw [hacc2, bind_ok]
    -- the two output vectors hold the products of the sixteen lanes, in order
    rw [show I32.bv 32#i32 = 0x20#32 from by decide] at hfstb
    rw [show I32.bv 49#i32 = 0x31#32 from by decide] at hsndb
    have hfstl : ∀ k < 8, laneOf 32 (bits fst) k = prod32 lhs rhs (8 * a0.val + k) := by
      intro k hk
      rw [hfstb, hp0b, hp1b, hlob, hhib, prod_lane_first _ _ k hk, prod32]
      rw [show laneOf 16 (bits lv) k = i16View lhs (16 * i2.val + k) from hlvb k (by omega),
        show laneOf 16 (bits rv) k = i16View rhs (16 * i3.val + k) from hrvb k (by omega),
        show 16 * i2.val + k = 8 * a0.val + k from by omega,
        show 16 * i3.val + k = 8 * a0.val + k from by omega]
    have hsndl : ∀ k < 8, laneOf 32 (bits snd) k = prod32 lhs rhs (8 * a0.val + 8 + k) := by
      intro k hk
      rw [hsndb, hp0b, hp1b, hlob, hhib, prod_lane_second _ _ k hk, prod32]
      rw [show laneOf 16 (bits lv) (8 + k) = i16View lhs (16 * i2.val + (8 + k)) from
          hlvb (8 + k) (by omega),
        show laneOf 16 (bits rv) (8 + k) = i16View rhs (16 * i3.val + (8 + k)) from
          hrvb (8 + k) (by omega),
        show 16 * i2.val + (8 + k) = 8 * a0.val + 8 + k from by omega,
        show 16 * i3.val + (8 + k) = 8 * a0.val + 8 + k from by omega]
    -- so the two stores add the product into the sixteen accumulator slots of this vector
    have hacc2v : ∀ t < 512, i32View acc2 t =
        if 8 * a0.val ≤ t ∧ t < 8 * a0.val + 16 then i32View acc t + prod32 lhs rhs t
        else i32View acc t := by
      intro t ht
      rw [hacc2b t ht]
      by_cases h1 : 8 * a1.val ≤ t ∧ t < 8 * a1.val + 8
      · rw [ite_eq_left h1, hv3b, Model.addEpi32, laneOf_ofLanes32 _ (by omega), hv2b,
          hsndl _ (by omega),
          accVec, laneOf_ofLanes32 _ (by omega), hacc1b _ (by omega),
          ite_eq_right (by omega : ¬(8 * a0.val ≤ 8 * a1.val + (t - 8 * a1.val)
            ∧ 8 * a1.val + (t - 8 * a1.val) < 8 * a0.val + 8)),
          ite_eq_left (by omega : 8 * a0.val ≤ t ∧ t < 8 * a0.val + 16),
          show 8 * a1.val + (t - 8 * a1.val) = t from by omega,
          show 8 * a0.val + 8 + (t - 8 * a1.val) = t from by omega]
      · rw [ite_eq_right h1, hacc1b t ht]
        by_cases h2 : 8 * a0.val ≤ t ∧ t < 8 * a0.val + 8
        · rw [ite_eq_left h2, hv1b, Model.addEpi32, laneOf_ofLanes32 _ (by omega), hvb,
            hfstl _ (by omega),
            accVec, laneOf_ofLanes32 _ (by omega),
            ite_eq_left (by omega : 8 * a0.val ≤ t ∧ t < 8 * a0.val + 16),
            show 8 * a0.val + (t - 8 * a0.val) = t from by omega]
        · rw [ite_eq_right h2, ite_eq_right (by omega : ¬(8 * a0.val ≤ t ∧ t < 8 * a0.val + 16))]
    apply WP.spec_mono (pointwise_mul_acc_loop0_loop0_spec iter1 acc2 lhs rhs block hblock
      (by rw [hend']; exact hend))
    intro r hr t ht
    rw [hr t ht, hacc2v t ht]
    by_cases h1 : 256 * block.val + 16 * iter1.start.val ≤ t ∧ t < 256 * block.val + 256
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬(8 * a0.val ≤ t ∧ t < 8 * a0.val + 16)),
        ite_eq_left (by omega : 256 * block.val + 16 * iter.start.val ≤ t
          ∧ t < 256 * block.val + 256)]
    · rw [ite_eq_right h1]
      by_cases h2 : 8 * a0.val ≤ t ∧ t < 8 * a0.val + 16
      · rw [ite_eq_left h2, ite_eq_left (by omega : 256 * block.val + 16 * iter.start.val ≤ t
          ∧ t < 256 * block.val + 256)]
      · rw [ite_eq_right h2, ite_eq_right (by omega : ¬(256 * block.val + 16 * iter.start.val ≤ t
          ∧ t < 256 * block.val + 256))]
  · let* ⟨ o, iter1, hnone, _ ⟩ ← core.iter.range.IteratorRange.next_Usize_none_spec
    rw [hnone]; simp only [WP.spec_ok]
    intro t ht
    rw [ite_eq_right (by omega)]
termination_by iter.«end».val - iter.start.val
decreasing_by scalar_decr_tac

/-- The outer loop: the two blocks. -/
theorem pointwise_mul_acc_loop0_spec (iter : core.ops.range.Range Usize)
    (acc : Array I32 512#usize) (lhs rhs : Array I16 512#usize) (hend : iter.«end».val = 2) :
    backend.avx2.ntt.pointwise_mul_acc_loop0 iter acc lhs rhs
      ⦃ (r : Array I32 512#usize) => ∀ t < 512,
          i32View r t =
            if 256 * iter.start.val ≤ t then i32View acc t + prod32 lhs rhs t
            else i32View acc t ⦄ := by
  have hz : ({ start := 0#usize, «end» := 16#usize } : core.ops.range.Range Usize).start.val = 0 :=
    rfl
  unfold backend.avx2.ntt.pointwise_mul_acc_loop0
  by_cases hlt : iter.start.val < iter.«end».val
  · let* ⟨ o, iter1, ho, hstart', hend' ⟩ ← core.iter.range.IteratorRange.next_Usize_some_spec
    rw [ho]; simp only
    apply WP.spec_bind (pointwise_mul_acc_loop0_loop0_spec { start := 0#usize, «end» := 16#usize }
      acc lhs rhs iter.start (by omega) rfl)
    intro acc1 hacc1
    apply WP.spec_mono (pointwise_mul_acc_loop0_spec iter1 acc1 lhs rhs (by rw [hend']; exact hend))
    intro r hr t ht
    rw [hr t ht, hacc1 t ht, hz, Nat.mul_zero, Nat.add_zero]
    by_cases h1 : 256 * iter1.start.val ≤ t
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬(256 * iter.start.val ≤ t
        ∧ t < 256 * iter.start.val + 256)), ite_eq_left (by omega : 256 * iter.start.val ≤ t)]
    · rw [ite_eq_right h1]
      by_cases h2 : 256 * iter.start.val ≤ t ∧ t < 256 * iter.start.val + 256
      · rw [ite_eq_left h2, ite_eq_left (by omega : 256 * iter.start.val ≤ t)]
      · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ 256 * iter.start.val ≤ t)]
  · let* ⟨ o, iter1, hnone, _ ⟩ ← core.iter.range.IteratorRange.next_Usize_none_spec
    rw [hnone]; simp only [WP.spec_ok]
    intro t ht
    rw [ite_eq_right (by omega)]
termination_by iter.«end».val - iter.start.val
decreasing_by scalar_decr_tac

/-- **What `pointwise_mul_acc` computes.**  Reading the `i32` operands as 512 `i16` and the `i64`
accumulator as 512 `i32`, it adds the lanewise product into every slot — independently, with no
carry between the two halves of an `i64`.  That is *not* the portable branch's `i32 × i32 → i64`
product; it is the two-prime CRT representation, where each `i32` holds one residue per prime. -/
theorem pointwise_mul_acc_lane_spec (acc : Array I32 512#usize) (lhs rhs : Array I16 512#usize) :
    backend.avx2.ntt.pointwise_mul_acc acc lhs rhs
      ⦃ (r : Array I32 512#usize) => ∀ t < 512,
          i32View r t = i32View acc t + prod32 lhs rhs t ⦄ := by
  have hz : ({ start := 0#usize, «end» := 2#usize } : core.ops.range.Range Usize).start.val = 0 :=
    rfl
  unfold backend.avx2.ntt.pointwise_mul_acc
  apply WP.spec_mono (pointwise_mul_acc_loop0_spec { start := 0#usize, «end» := 2#usize }
    acc lhs rhs rfl)
  intro r hr t ht
  rw [hr t ht, hz, Nat.mul_zero, ite_eq_left (Nat.zero_le t)]

end Kopis.Avx2
