import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite coefficient extraction for functions in disjoint variables.
Only finitely many test points per factor are needed. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

/-- The coordinate functional on a finite independent family of functions
is a finite linear combination of evaluations. -/
theorem rayFiniteEvaluationRows {F X J : Type} [Field F] [Fintype J] [DecidableEq J]
    (f : J → X → F) (independent : LinearIndependent F f) (j : J) :
    ∃ c : X →₀ F, ∀ k : J,
      ∑ x ∈ c.support, c x * f k x = if j = k then 1 else 0 := by
  classical
  let T := Fintype.linearCombination F f
  let row (x : X) : Module.Dual F (J → F) := (LinearMap.proj x).comp T
  have complete : Submodule.span F (Set.range row) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro a ha
    have nz : T a ≠ 0 := by
      intro zero
      apply ha
      exact funext ((Fintype.linearIndependent_iff.mp independent) a zero)
    obtain ⟨x, hx⟩ : ∃ x, T a x ≠ 0 := by
      by_contra! h
      apply nz
      funext x
      exact h x
    exact ⟨row x, Set.mem_range_self x, hx⟩
  have fromRows : (LinearMap.proj j : Module.Dual F (J → F)) ∈
      Submodule.span F (Set.range row) := by rw [complete]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp fromRows
  refine ⟨c, fun k => ?_⟩
  have atBasis := DFunLike.congr_fun hc (Pi.single k 1)
  change ((Finsupp.linearCombination F row) c) (Pi.single k 1) = (Pi.single k 1 : J → F) j at atBasis
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at atBasis
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at atBasis
  have single (x : X) : row x (Pi.single k 1) = f k x := by
    change T (Pi.single k 1) x = f k x
    rw [Fintype.linearCombination_apply_single]
    simp
  simpa only [single, Pi.single_apply, eq_comm] using atBasis

/-- Products of independent lists in independent variables are linearly
independent, including a product over an empty set of blocks. -/
theorem raySeparateVariables {F I : Type} [Field F] [Fintype I]
    {J X : I → Type} [∀ i, Fintype (J i)]
    (f : ∀ i, J i → X i → F) (independent : ∀ i, LinearIndependent F (f i)) :
    LinearIndependent F (fun a : ∀ i, J i => fun x : ∀ i, X i => ∏ i, f i (a i) (x i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coef zero a
  choose c recover using fun i => rayFiniteEvaluationRows (f i) (independent i) (a i)
  let U (i : I) := ↥(c i).support
  have localRows (i : I) (j : J i) :
      (∑ x : U i, c i x * f i j x) = if a i = j then 1 else 0 := by
    exact (Finset.sum_coe_sort (c i).support (fun x => c i x * f i j x)).trans (recover i j)
  have full (j : ∀ i, J i) :
      (∑ x : ∀ i, U i, ∏ i, c i (x i) * f i (j i) (x i)) = if a = j then 1 else 0 := by
    rw [← Fintype.prod_sum (κ := U) (fun i x => c i x * f i (j i) x)]
    simp only [localRows]
    by_cases same : a = j
    · simp [same]
    · rw [if_neg same]
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ j i := by
        by_contra! all
        exact same (funext all)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have atPoint (x : ∀ i, U i) : ∑ j : ∀ i, J i, coef j * ∏ i, f i (j i) (x i) = 0 := by
    have evaluated := congrFun zero (fun i => (x i).val)
    simpa only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] using evaluated
  calc
    coef a = ∑ j : ∀ i, J i, coef j * (if a = j then 1 else 0) := by simp
    _ = ∑ j : ∀ i, J i, coef j * (∑ x : ∀ i, U i, ∏ i, c i (x i) * f i (j i) (x i)) := by
      simp only [full]
    _ = ∑ x : ∀ i, U i, (∏ i, c i (x i)) * ∑ j : ∀ i, J i, coef j * ∏ i, f i (j i) (x i) := by
      simp only [Finset.prod_mul_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      ext x
      congr 1
      ext j
      ac_rfl
    _ = 0 := by simp only [atPoint, mul_zero, Finset.sum_const_zero]

end ArticleI.Manuscript
