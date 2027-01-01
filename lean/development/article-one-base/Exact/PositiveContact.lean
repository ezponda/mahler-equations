import Exact.FastDescent

/-! Applying quantitative elimination to an actual mixed list.
Independence of the whole list ensures nonvanishing after collection. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {Y I : Type} [Fintype I] [Fintype Y] {y : Y → Series} {x : I → Series} {p h d : ℕ}

abbrev StageExp (Y I : Type) := Option (Y ⊕ I) →₀ ℕ

def slowIndex (m : StageExp Y I) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (i.map Sum.inl))

def fastIndex (m : StageExp Y I) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (some (.inr i)))

def collectFast (y : Y → Series) (P : Form (Y ⊕ I)) : GermPoly I :=
  ∑ a ∈ P.support, monomial (fastIndex a)
    (aeval (assign PowerSeries.X y) (monomial (slowIndex a) (P.coeff a)))

theorem collectValue (y : Y → Series) (x : I → Series) (P : Form (Y ⊕ I)) :
    eval x (collectFast y P) = aeval (assign PowerSeries.X (Sum.elim y x)) P := by
  rw [collectFast,map_sum,testExpansion]
  apply sum_congr rfl
  intro a _
  rw [eval_monomial,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp [Fintype.prod_option,Algebra.smul_def,powers,Fintype.prod_sum_type,
    slowIndex,fastIndex,assign,mul_assoc]

theorem collectBounds {P : Form (Y ⊕ I)} (deg : Degrees h d P) :
    limited d (collectFast y P) ∧ priced y h d (collectFast y P) := by
  constructor
  · intro m t
    rw [collectFast,coeff_sum]
    apply sum_eq_zero
    intro a ha
    rw [coeff_monomial,if_neg]
    intro e
    have r := (deg a ha).2
    rw [Finsupp.degree_eq_sum,Fintype.sum_option,Fintype.sum_sum_type] at r
    rw [← e,Finsupp.degree_eq_sum] at t
    change d < ∑ i : I, a (some (.inr i)) at t
    omega
  · intro m
    rw [collectFast,coeff_sum]
    apply Submodule.sum_mem
    intro a ha
    rw [coeff_monomial]
    split
    · refine ⟨_,?_,rfl⟩
      intro i hi
      have e : slowIndex a = i := by
        by_contra v
        exact mem_support_iff.mp hi (by simp [coeff_monomial,v])
      subst i
      obtain ⟨le,t⟩ := deg a ha
      refine ⟨le,?_⟩
      rw [Finsupp.degree_eq_sum,Fintype.sum_option,Fintype.sum_sum_type] at t
      rw [Finsupp.degree_eq_sum,Fintype.sum_option]
      change a none + (∑ i : Y, a (some (.inl i))) ≤ d + a none
      omega
    exact Submodule.zero_mem _

theorem positiveContact (hp : p.Prime) (fy : ∀ j, y j ∈ fixedMod p)
    (fx : ∀ i, x i ∈ fixedMod p) (li : LinearIndependent K (cl ∘ Sum.elim y x))
    (step : positiveStep p y x) (hy : contactList y) : contactList (Sum.elim y x) := by
  have ly : LinearIndependent K (cl ∘ y) :=
    li.comp (Sum.inl : Y → Y ⊕ I) Sum.inl_injective
  have allFix : ∀ i, Sum.elim y x i ∈ fixedMod p := by
    rintro (i|i);exact fy i;exact fx i
  intro d
  obtain ⟨C,c⟩ := fastPrecision hp fy ly fx step hy d d
  refine ⟨C,?_⟩
  intro h P ne deg
  obtain ⟨bd,a⟩ := collectBounds (y:=y) deg
  have n : collectFast y P ≠ 0 := by
    intro z
    apply fixedTest hp allFix li ne
    rw [← collectValue,z,map_zero]
  by_contra! e
  have v : eval x (collectFast y P) ∈ precision (C*(h+1)+1) := by
    rw [collectValue]
    exact Ideal.mem_span_singleton.mpr (PowerSeries.X_pow_dvd_iff.mpr (fun i hi => e i (by omega)))
  exact (Nat.not_succ_le_self _) (c h _ _ n bd a v)
end ArticleI
