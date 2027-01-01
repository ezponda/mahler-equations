import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Smith decompositions over `K[[u]]` and truncation (Article II, label `profiles:smith`)

`M` is a finite matrix with entries in the discrete valuation ring `K[[u]]`.

* `SmithBases M r e`: bases of the source and of the target in which `M` is diagonal with nonzero entries
  `u^{e_1}, …, u^{e_r}`; these are the nonzero invariant factors of `M` up to units.
* `exists_smithBases`: every `M` has one.
* `truncMatrix M n`: the matrix over `K` of `M` on vectors of series modulo `u^n`, in the coordinates given by the
  coefficients of `1, u, …, u^{n-1}`.
* `rank_truncMatrix`: its rank is `∑ i, max(0, n - e_i)`.
* `exponents_unique`: these ranks, for all `n`, determine the exponents up to order.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open PowerSeries Finset
open scoped Classical Matrix

variable {K : Type} [Field K] {S C : Type} [Fintype S] [Fintype C]

/-- A Smith decomposition of `M`: a basis `row` of the target and a basis `col` of the source such that `M` sends the
first `r` vectors of `col` to `u^{e_i}` times distinct vectors of `row` and the others to zero. -/
structure SmithBases (M : Matrix S C K⟦X⟧) (r : ℕ) (e : Fin r → ℕ) where
  /-- the basis of the target -/
  row : Module.Basis S K⟦X⟧ (S → K⟦X⟧)
  /-- the vectors of `row` that occur -/
  place : Fin r ↪ S
  /-- the number of zero columns -/
  rest : ℕ
  /-- the basis of the source -/
  col : Module.Basis (Fin r ⊕ Fin rest) K⟦X⟧ (C → K⟦X⟧)
  diag : ∀ i, M *ᵥ col (Sum.inl i) = (X ^ e i : K⟦X⟧) • row (place i)
  zero : ∀ j, M *ᵥ col (Sum.inr j) = 0

/-- Every finite matrix over `K[[u]]` has a Smith decomposition. -/
theorem exists_smithBases (M : Matrix S C K⟦X⟧) : ∃ (r : ℕ) (e : Fin r → ℕ), Nonempty (SmithBases M r e) := by
  let g := M.mulVecLin
  obtain ⟨r, snf⟩ := (LinearMap.range g).smithNormalForm (Pi.basisFun K⟦X⟧ S)
  have ha : ∀ i, snf.a i ≠ 0 := by
    intro i h
    have h1 := snf.snf i
    rw [h, zero_smul] at h1
    exact snf.bN.ne_zero i (Subtype.ext h1)
  have hu : ∀ i, ∃ (n : ℕ) (u : K⟦X⟧ˣ), snf.a i = u.val * X ^ n := fun i =>
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (ha i) X_irreducible
  choose e u hu using hu
  have hw : ∀ i, ∃ w, g w = (X ^ e i : K⟦X⟧) • snf.bM (snf.f i) := by
    intro i
    obtain ⟨w, hw⟩ := (snf.bN i).property
    refine ⟨((u i)⁻¹ : K⟦X⟧ˣ).val • w, ?_⟩
    rw [map_smul, hw, snf.snf, hu, smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
  choose w hw using hw
  obtain ⟨t, p⟩ := (LinearMap.ker g).basisOfPid (Pi.basisFun K⟦X⟧ C)
  have hp (j : Fin t) : g (p j).val = 0 := (p j).property
  let c : Fin r ⊕ Fin t → (C → K⟦X⟧) := Sum.elim w (fun j => (p j).val)
  have gc (α : Fin r ⊕ Fin t → K⟦X⟧) :
      g (∑ k, α k • c k) = ∑ i, (α (Sum.inl i) * X ^ e i) • snf.bM (snf.f i) := by
    rw [map_sum, Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, map_smul, hw, hp, smul_zero, sum_const_zero, add_zero, smul_smul]
  have ind := Fintype.linearIndependent_iff.mp (snf.bM.linearIndependent.comp _ snf.f.injective)
  have li : LinearIndependent K⟦X⟧ c := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have h1 := gc α
    rw [hα, map_zero] at h1
    have h2 : ∀ i, α (Sum.inl i) = 0 := fun i =>
      (mul_eq_zero.mp (ind (fun i => α (Sum.inl i) * X ^ e i) h1.symm i)).resolve_right
        (pow_ne_zero _ X_ne_zero)
    have h3 : ∑ j, α (Sum.inr j) • p j = 0 := by
      apply Subtype.ext
      rw [Fintype.sum_sum_type] at hα
      simpa [c, h2] using hα
    have h4 := Fintype.linearIndependent_iff.mp p.linearIndependent _ h3
    rintro (i | j)
    · exact h2 i
    · exact h4 j
  have span : ⊤ ≤ Submodule.span K⟦X⟧ (Set.range c) := by
    intro v _
    have mem (k : Fin r ⊕ Fin t) : c k ∈ Submodule.span K⟦X⟧ (Set.range c) :=
      Submodule.subset_span (Set.mem_range_self k)
    let y : LinearMap.range g := ⟨g v, LinearMap.mem_range_self g v⟩
    let β := snf.bN.repr y
    have hy : g v = ∑ i, (β i * snf.a i) • snf.bM (snf.f i) := by
      have h1 := congrArg Subtype.val (snf.bN.sum_repr y)
      change _ = g v at h1
      rw [← h1, Submodule.coe_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [Submodule.coe_smul, snf.snf, smul_smul]
    let v0 := ∑ i, (β i * u i) • w i
    have h0 : v - v0 ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, hy, map_sum, sub_eq_zero]
      refine sum_congr rfl (fun i _ => ?_)
      rw [map_smul, hw, smul_smul, hu, mul_assoc]
    have h1 : v - v0 ∈ Submodule.span K⟦X⟧ (Set.range c) := by
      have h2 := congrArg Subtype.val (p.sum_repr ⟨v - v0, h0⟩)
      change _ = v - v0 at h2
      rw [← h2, Submodule.coe_sum]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (mem (Sum.inr j)))
    have h2 : v0 ∈ Submodule.span K⟦X⟧ (Set.range c) :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (mem (Sum.inl i)))
    simpa using Submodule.add_mem _ h1 h2
  refine ⟨r, e, ⟨⟨snf.bM, snf.f, t, Module.Basis.mk li span, fun i => ?_, fun j => ?_⟩⟩⟩
  · rw [Module.Basis.mk_apply]
    exact hw i
  · rw [Module.Basis.mk_apply]
    exact hp j

/-! ### Truncation -/

/-- The coefficients of `1, u, …, u^{n-1}` of a vector of series. -/
def trunc (S : Type) (n : ℕ) : (S → K⟦X⟧) →ₗ[K] (S × Fin n → K) where
  toFun v p := coeff p.2.val (v p.1)
  map_add' v w := by
    funext p
    simp
  map_smul' c v := by
    funext p
    simp

omit [Fintype S] in
theorem trunc_apply (n : ℕ) (v : S → K⟦X⟧) (p : S × Fin n) : trunc S n v p = coeff p.2.val (v p.1) := rfl

omit [Fintype S] in
theorem trunc_surjective (n : ℕ) : Function.Surjective (trunc (K := K) S n) := by
  intro y
  refine ⟨fun s => PowerSeries.mk fun i => if h : i < n then y (s, ⟨i, h⟩) else 0, ?_⟩
  funext p
  rw [trunc_apply, coeff_mk, dite_eq_left p.2.isLt]

omit [Fintype S] in
theorem trunc_eq_zero_iff (n : ℕ) (v : S → K⟦X⟧) :
    trunc S n v = 0 ↔ ∃ w : S → K⟦X⟧, v = (X ^ n : K⟦X⟧) • w := by
  constructor
  · intro h
    have h1 : ∀ s, (X ^ n : K⟦X⟧) ∣ v s := by
      intro s
      rw [X_pow_dvd_iff]
      intro m hm
      exact congrFun h (s, ⟨m, hm⟩)
    choose w hw using h1
    exact ⟨w, funext hw⟩
  · rintro ⟨w, rfl⟩
    funext p
    rw [trunc_apply, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul', ite_eq_right (by have := p.2.isLt; omega)]
    rfl

/-- The matrix of `M` modulo `u^n` over `K`: the entry of the rows `(s,j)` and `(c,i)` is the coefficient of
`u^{j-i}` in `M s c`, and zero if `i > j`. -/
def truncMatrix (M : Matrix S C K⟦X⟧) (n : ℕ) : Matrix (S × Fin n) (C × Fin n) K := fun p q =>
  if q.2.val ≤ p.2.val then coeff (p.2.val - q.2.val) (M p.1 q.1) else 0

omit [Fintype S] in
theorem trunc_mulVec (M : Matrix S C K⟦X⟧) (n : ℕ) (c : C → K⟦X⟧) :
    trunc S n (M *ᵥ c) = truncMatrix M n *ᵥ trunc C n c := by
  funext ⟨s, j⟩
  change coeff j.val (∑ k, M s k * c k) = ∑ q, truncMatrix M n (s, j) q * trunc C n c q
  rw [map_sum, Fintype.sum_prod_type]
  refine sum_congr rfl (fun k _ => ?_)
  let f : ℕ → K := fun i => (if i ≤ j.val then coeff (j.val - i) (M s k) else 0) * coeff i (c k)
  change _ = ∑ i : Fin n, f i.val
  rw [Fin.sum_univ_eq_sum_range f n, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (c k) * coeff b (M s k))]
  have sub : range (j.val + 1) ⊆ range n := range_subset_range.mpr j.isLt
  rw [← sum_subset sub (fun i _ hi => by
    simp only [f]
    rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hi), zero_mul])]
  refine sum_congr rfl (fun i hi => ?_)
  simp only [f]
  rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hi)), mul_comm]

/-- The vectors `M c`, as a `K`-subspace. -/
def image (M : Matrix S C K⟦X⟧) : Submodule K (S → K⟦X⟧) :=
  (LinearMap.range M.mulVecLin).restrictScalars K

omit [Fintype S] in
theorem mem_image' (M : Matrix S C K⟦X⟧) (v : S → K⟦X⟧) : v ∈ image M ↔ ∃ c, M *ᵥ c = v := Iff.rfl

omit [Fintype S] in
theorem rank_eq_finrank_image (M : Matrix S C K⟦X⟧) (n : ℕ) :
    (truncMatrix M n).rank = Module.finrank K ((image M).map (trunc S n)) := by
  have e : LinearMap.range (truncMatrix M n).mulVecLin = (image M).map (trunc S n) := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨d, rfl⟩
      obtain ⟨c, rfl⟩ := trunc_surjective n d
      exact ⟨M *ᵥ c, ⟨c, rfl⟩, trunc_mulVec M n c⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨trunc C n c, (trunc_mulVec M n c).symm⟩
  rw [Matrix.rank, e]

/-- Two linear maps with the same kernel have images of the same dimension on every subspace. -/
theorem finrank_map_eq_of_ker_eq {V W W' : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W'] (f : V →ₗ[K] W) (g : V →ₗ[K] W') (h : LinearMap.ker f = LinearMap.ker g)
    (N : Submodule K V) : Module.finrank K (N.map f) = Module.finrank K (N.map g) := by
  have h' : LinearMap.ker (f.comp N.subtype) = LinearMap.ker (g.comp N.subtype) := by
    rw [LinearMap.ker_comp, LinearMap.ker_comp, h]
  rw [← Submodule.range_subtype N, ← LinearMap.range_comp, ← LinearMap.range_comp]
  exact (((f.comp N.subtype).quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ h')).trans
    (g.comp N.subtype).quotKerEquivRange).finrank_eq

section Rank
variable {M : Matrix S C K⟦X⟧} {r : ℕ} {e : Fin r → ℕ} (B : SmithBases M r e)

/-- Truncation in the coordinates of the basis `row`. -/
def coordTrunc (n : ℕ) : (S → K⟦X⟧) →ₗ[K] (S × Fin n → K) :=
  (trunc S n).comp (B.row.equivFun.toLinearMap.restrictScalars K)

theorem ker_coordTrunc (n : ℕ) : LinearMap.ker (trunc (K := K) S n) = LinearMap.ker (coordTrunc B n) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, trunc_eq_zero_iff]
  change _ ↔ trunc S n (B.row.equivFun v) = 0
  rw [trunc_eq_zero_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨B.row.equivFun w, map_smul _ _ _⟩
  · rintro ⟨w, hw⟩
    refine ⟨B.row.equivFun.symm w, ?_⟩
    rw [← map_smul, ← hw, LinearEquiv.symm_apply_apply]

/-- The surviving positions: `u^{e_i + j}`, `j < n - e_i`, at the place `i`. -/
def position (n : ℕ) (p : Σ i : Fin r, Fin (n - e i)) : S × Fin n :=
  (B.place p.1, ⟨e p.1 + p.2.val, by have := p.2.isLt; omega⟩)

omit [Fintype S] in
theorem position_injective (n : ℕ) : Function.Injective (position B n) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h1 : i = i' := B.place.injective (congrArg Prod.fst h)
  subst h1
  have h2 := congrArg (fun p : S × Fin n => p.2.val) h
  change e i + j.val = e i + j'.val at h2
  rw [Fin.ext (Nat.add_left_cancel h2)]

theorem coord_mulVec (c : C → K⟦X⟧) (s : S) :
    B.row.equivFun (M *ᵥ c) s = ∑ i, if s = B.place i then B.col.repr c (Sum.inl i) * X ^ e i else 0 := by
  have h : M *ᵥ c = ∑ i, (B.col.repr c (Sum.inl i) * X ^ e i) • B.row (B.place i) := by
    conv_lhs => rw [← B.col.sum_repr c]
    change M.mulVecLin _ = _
    rw [map_sum, Fintype.sum_sum_type]
    simp only [map_smul, Matrix.mulVecLin_apply, B.diag, B.zero, smul_zero, sum_const_zero, add_zero, smul_smul]
  rw [h, map_sum, Finset.sum_apply]
  refine sum_congr rfl (fun i _ => ?_)
  rw [map_smul, Pi.smul_apply, Module.Basis.equivFun_self, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact if_congr eq_comm rfl rfl

theorem image_coordTrunc (n : ℕ) : (image M).map (coordTrunc B n) =
    Submodule.span K (Set.range (fun p => Pi.single (position B n p) (1 : K))) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    have h : coordTrunc B n (M *ᵥ c) = ∑ i, ∑ j : Fin (n - e i),
        coeff j.val (B.col.repr c (Sum.inl i)) • Pi.single (position B n ⟨i, j⟩) (1 : K) := by
      funext ⟨s, k⟩
      change coeff k.val (B.row.equivFun (M *ᵥ c) s) = _
      rw [coord_mulVec, map_sum, Finset.sum_apply]
      refine sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, position, Prod.mk.injEq]
      by_cases hs : s = B.place i
      · simp only [hs, true_and, ite_true]
        rw [coeff_mul_X_pow']
        by_cases hk : e i ≤ k.val
        · rw [ite_eq_left hk, sum_eq_single (⟨k.val - e i, by have := k.isLt; omega⟩ : Fin (n - e i))]
          · rw [ite_eq_left (Fin.ext (by simp only; omega))]
          · intro j _ hj
            exact ite_eq_right (fun h => hj (Fin.ext (by have := congrArg Fin.val h; simp only at this ⊢; omega)))
          · intro h
            exact absurd (mem_univ _) h
        · rw [ite_eq_right hk]
          exact (sum_eq_zero (fun j _ => ite_eq_right (fun h => hk (by
            have := congrArg Fin.val h
            simp only at this
            omega)))).symm
      · simp [hs]
    change coordTrunc B n (M *ᵥ c) ∈ _
    rw [h]
    exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩)))
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨M *ᵥ ((X ^ j.val : K⟦X⟧) • B.col (Sum.inl i)), ⟨_, rfl⟩, ?_⟩
    funext ⟨s, k⟩
    change coeff k.val (B.row.equivFun (M *ᵥ _) s) =
      (Pi.single (position B n ⟨i, j⟩) (1 : K) : S × Fin n → K) (s, k)
    have h : B.row.equivFun (M *ᵥ ((X ^ j.val : K⟦X⟧) • B.col (Sum.inl i))) s =
        if s = B.place i then (X ^ (e i + j.val) : K⟦X⟧) else 0 := by
      rw [Matrix.mulVec_smul, B.diag, smul_smul, map_smul, Pi.smul_apply, Module.Basis.equivFun_self,
        smul_eq_mul, mul_ite, mul_one, mul_zero, ← pow_add, add_comm]
      exact if_congr eq_comm rfl rfl
    rw [h, Pi.single_apply]
    simp only [position, Prod.mk.injEq]
    by_cases hs : s = B.place i
    · simp only [hs, true_and, ite_true, coeff_X_pow, Fin.ext_iff]
    · simp [hs]

include B in
/-- **The rank modulo `u^n`** of a matrix with nonzero invariant factors `u^{e_1}, …, u^{e_r}` is
`∑ i, max(0, n - e_i)`. -/
theorem rank_truncMatrix (n : ℕ) : (truncMatrix M n).rank = ∑ i, (n - e i) := by
  have li : LinearIndependent K (fun p => (Pi.single (position B n p) (1 : K) : S × Fin n → K)) := by
    have h := (Pi.basisFun K (S × Fin n)).linearIndependent.comp _ (position_injective B n)
    convert h using 1
    funext p
    rw [Function.comp_apply, Pi.basisFun_apply]
  rw [rank_eq_finrank_image, finrank_map_eq_of_ker_eq _ _ (ker_coordTrunc B n), image_coordTrunc,
    finrank_span_eq_card li, Fintype.card_sigma]
  simp only [Fintype.card_fin]

end Rank

/-! ### The exponents are determined -/

theorem sum_succ_sub {r : ℕ} (e : Fin r → ℕ) (n : ℕ) :
    ∑ i, (n + 1 - e i) = ∑ i, (n - e i) + (univ.filter (fun i => e i ≤ n)).card := by
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  split <;> omega

/-- The sums `∑ i, max(0, n - e_i)`, for all `n`, determine the exponents up to order. -/
theorem exponents_unique {r r' : ℕ} {e : Fin r → ℕ} {e' : Fin r' → ℕ}
    (h : ∀ n, ∑ i, (n - e i) = ∑ i, (n - e' i)) :
    (univ : Finset (Fin r)).val.map e = (univ : Finset (Fin r')).val.map e' := by
  have le (n : ℕ) : (univ.filter (fun i => e i ≤ n)).card = (univ.filter (fun i => e' i ≤ n)).card := by
    have h1 := h (n + 1)
    rw [sum_succ_sub, sum_succ_sub, h n] at h1
    exact Nat.add_left_cancel h1
  have split {s : ℕ} (f : Fin s → ℕ) (n : ℕ) : (univ.filter (fun i => f i ≤ n + 1)).card =
      (univ.filter (fun i => f i ≤ n)).card + (univ.filter (fun i => n + 1 = f i)).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union]
      omega
    · rw [disjoint_filter]
      intro i _ h1 h2
      omega
  ext n
  rw [Multiset.count_map, Multiset.count_map]
  change (univ.filter (fun i => n = e i)).card = (univ.filter (fun i => n = e' i)).card
  cases n with
  | zero =>
    have h0 := le 0
    simpa only [Nat.le_zero, eq_comm] using h0
  | succ n =>
    have h1 := le (n + 1)
    rw [split e, split e', le n] at h1
    exact Nat.add_left_cancel h1

end CandidateII.Zeros
