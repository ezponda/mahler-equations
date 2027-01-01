import ArticleOne.I4BaseRecurrence
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K σ J : Type} [Field K] [NumberField K] {a : ℕ} [DecidableEq σ] [Fintype σ] [Fintype J]

theorem presentation (ha : 0 < a) (D : MvPolynomial σ (Away K a)) (hd : D.coeff 0 = 1)
    (F : J → MvPowerSeries σ (Away K a))
    (h : ∀ i, ∃ N : MvPolynomial σ (Away K a), (D : MvPowerSeries σ (Away K a))*F i = N) :
    ∃ (u : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ i n t, size t < n →
      Cover (((a:Away K a)^u)^n * coeff t (F i)) (C^n) := by
  choose N eq using h
  let Q := 1-D
  let s := Q.support.image (fun t => Q.coeff t) ∪
    univ.biUnion (fun i => (N i).support.image (fun t => (N i).coeff t))
  obtain ⟨u,L,l,c⟩ := finiteCover s ha
  let C := max 1 (max ((a:ℝ)^u) (L+Q.support.card*L))
  refine ⟨u,C,le_max_left _ _,fun i => ?_⟩
  apply recurrence Q (N i) _ (F i) _ l ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  · intro t b
    exact c _ (mem_union_left _ (mem_image_of_mem _ b))
  · intro t
    by_cases b : (N i).coeff t = 0
    · rw [b,mul_zero]; exact coverZero (zero_le_one.trans l)
    exact c _ (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr b)⟩))
  · simp [Q,hd]
  · rw [← eq i]
    have g : (Q : MvPowerSeries σ (Away K a)) = 1 - D := by
      ext t
      simp [Q,MvPolynomial.coeff_coe,MvPolynomial.coeff_sub,MvPolynomial.coeff_one,coeff_one,eq_comm]
    rw [g,sub_mul,one_mul]; abel
end I4Base.Reduction
