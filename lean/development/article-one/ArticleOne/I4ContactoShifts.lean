import ArticleOne.I4ContactoEval
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} {E : List ℤ} {L m d H G : ℕ}

structure Shifts (f τ : I → Series) (E : List ℤ) (d H G : ℕ) where
  T : ℕ → Set ℕ
  start : ∀ (l j : ℕ), (j:ℤ) ∈ E → (j:ℕ) ∈ T l
  step : ∀ l a b i, a ∈ T l → a+b ≤ H → PowerSeries.coeff b (f i-τ i) ≠ 0 → a+b ∈ T (l+1)
  sep : ∀ a ∈ T d, ∀ b ∈ T d, a < b → a+G < b

lemma termThrough {f τ : I → Series} {D : ℕ} (s : Shifts f τ E D H G)
    {P : Form I} (p : SmallTerm E L d P) :
    ∀ n ≤ H, PowerSeries.coeff n (aeval (formalInputs f τ) P) ≠ 0 → n ∈ s.T d := by
  induction p with
  | start d j c hj _ =>
    intro n _ h
    have e : n = j := by
      by_contra ne
      apply h
      simp [formalInputs,PowerSeries.coeff_X_pow,ne]
    exact e.symm ▸ s.start d j hj
  | step h i ih =>
    intro n le nz
    rw [map_mul,aeval_X,PowerSeries.coeff_mul] at nz
    obtain ⟨⟨a,b⟩,m,t⟩ := exists_ne_zero_of_sum_ne_zero nz
    have e : a+b=n := mem_antidiagonal.mp m
    subst n
    exact s.step _ a b i (ih _ (by omega) (left_ne_zero_of_mul t)) le (right_ne_zero_of_mul t)

theorem offerGap {f τ : I → Series} (s : Shifts f τ E d H G)
    {P : Form I} (p : Offer E L m d P) {w : ℕ} (room : w+G ≤ H)
    (lead : PowerSeries.coeff w (aeval (formalInputs f τ) P) ≠ 0) :
    ∀ j, 0 < j → j ≤ G → PowerSeries.coeff (w+j) (aeval (formalInputs f τ) P) = 0 := by
  have through (n) (hn : n ≤ H) (h : PowerSeries.coeff n (aeval (formalInputs f τ) P) ≠ 0) :
      n ∈ s.T d := by
    obtain ⟨_,_,_,small,rfl⟩ := p
    rw [map_sum,map_sum] at h
    obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero h
    exact termThrough s (small i) n hn nz
  intro j hj gj
  exact not_not.mp (protectedGap _ _ through s.sep lead room j hj gj)
