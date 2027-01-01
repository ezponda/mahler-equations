import ArticleOne.I4ContactoGrid
open ArticleI Finset Real NumberField Module MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} (L : IntermediateField ℚ K) [NumberField L]

theorem gridCard (t : Finset (I →₀ ℕ)) :
    Fintype.card (Grid L t) = Module.finrank ℚ L * t.card := by
  rw [finrank_eq_card_basis (integralBasis L)]
  simp [Grid,mul_comm]

def gridBasis (t : Finset (I →₀ ℕ)) {n : ℕ} (e : Fintype.card (Grid L t) = n) :=
  gridTerm L t ∘ (Fintype.equivFinOfCardEq e).symm

theorem gridLin (t : Finset (I →₀ ℕ)) {n : ℕ} (e : Fintype.card (Grid L t) = n) :
    LinearIndependent ℚ (gridBasis L t e) :=
  (gridIndependent L t).comp _ (Fintype.equivFinOfCardEq e).symm.injective

theorem gridCoordinates (t : Finset (I →₀ ℕ)) {n : ℕ} (e : Fintype.card (Grid L t) = n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : MvPolynomial I K, P.support ⊆ t →
      ∀ A : ℝ, 0 ≤ A → IntegralHouse L P A →
      ∃ c : Fin n → ℤ, (∀ i, |c i| ≤ (⌈B*A⌉₊:ℤ)) ∧ P = latticeMap (gridBasis L t e) c := by
  obtain ⟨B,p,b⟩ := gridHouse L t
  refine ⟨B,p,?_⟩
  intro P sub A pa h
  obtain ⟨c,bd,eq⟩ := b P sub A pa h
  let f := Fintype.equivFinOfCardEq e
  refine ⟨c ∘ f.symm,?_,?_⟩
  · intro j
    exact_mod_cast (bd (f.symm j)).trans (Nat.le_ceil _)
  refine eq.trans ?_
  change _ = ∑ i, ((c ∘ f.symm) i:K) • gridBasis L t e i
  exact Fintype.sum_equiv f _ _ (by intro i; simp [gridBasis,f])

theorem gridProduct (t : Finset (I →₀ ℕ)) (R : MvPolynomial I K)
    {A B : ℝ} (pa : 0 ≤ A) (pb : 0 ≤ B) (h : IntegralHouse L R A)
    (bound : ∀ i, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (integralBasis L i)‖ ≤ B)
    (i : Grid L t) : IntegralHouse L (R*gridTerm L t i) (A*B) := by
  intro j
  rw [gridTerm,mul_comm,coeff_mul]
  by_cases le : i.1.val ≤ j
  · obtain ⟨x,eq,int,house⟩ := h (j-i.1.val)
    refine ⟨integralBasis L i.2*x,?_,?_,?_⟩
    · rw [sum_eq_single (i.1.val,j-i.1.val)]
      · simp only [coeff_monomial,ite_true,← eq]; rfl
      · rintro ⟨a,b⟩ m ne
        have ab : a+b=j := mem_antidiagonal.mp m
        have na : i.1.val ≠ a := by
          intro u
          subst a
          apply ne
          rw [← ab,add_tsub_cancel_left]
        rw [coeff_monomial,ite_eq_right na,zero_mul]
      · simp [mem_antidiagonal,add_tsub_cancel_of_le le]
    · exact (show IsIntegral ℤ (integralBasis L i.2) from by rw [integralBasis_apply]; exact
        (NumberField.RingOfIntegers.basis L i.2).property).mul int
    intro σ
    rw [map_mul,norm_mul,mul_comm A]
    exact mul_le_mul (bound _ _) (house σ) (norm_nonneg _) pb
  refine ⟨0,?_,isIntegral_zero,by simp [mul_nonneg pa pb]⟩
  symm
  apply sum_eq_zero
  rintro ⟨a,b⟩ m
  have ab : a+b=j := mem_antidiagonal.mp m
  have na : i.1.val ≠ a := by
    intro e
    apply le
    rw [e,← ab]
    exact le_self_add
  rw [coeff_monomial,ite_eq_right na,zero_mul]
