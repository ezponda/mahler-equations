import ArticleOne.I4ContactoIntegralBasis
open ArticleI Finset Real NumberField Module MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} (L : IntermediateField ℚ K) [NumberField L]

def IntegralHouse (P : MvPolynomial I K) (A : ℝ) :=
  ∀ j, ∃ x : L, (x:K) = P.coeff j ∧ IsIntegral ℤ x ∧ ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ A

abbrev Grid (t : Finset (I →₀ ℕ)) := ↥t × IB L
def gridTerm (t : Finset (I →₀ ℕ)) (i : Grid L t) : MvPolynomial I K :=
  monomial i.1.val (integralBasis L i.2).val

theorem gridHouse (t : Finset (I →₀ ℕ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : MvPolynomial I K, P.support ⊆ t →
      ∀ A : ℝ, 0 ≤ A → IntegralHouse L P A →
      ∃ c : Grid L t → ℤ, (∀ i, |(c i:ℝ)| ≤ B*A) ∧
        P = ∑ i, (c i:K) • gridTerm L t i := by
  obtain ⟨B,p,b⟩ := coordinateHouse L
  refine ⟨B,p,?_⟩
  intro P sub A pa h
  choose x eq int house using h
  choose c bd e using fun j => b (x j) (int j) A pa (house j)
  refine ⟨fun i => c i.1.val i.2,fun i => bd _ _,?_⟩
  rw [Fintype.sum_prod_type]
  have z : P = ∑ j ∈ t, monomial j (P.coeff j) := by
    refine (as_sum P).trans (sum_subset sub ?_)
    intro i _ ne
    rw [notMem_support_iff.mp ne,map_zero]
  refine z.trans ?_
  rw [← sum_attach]
  apply sum_congr rfl
  intro j _
  rw [← eq,e]
  change monomial j.val (L.val (∑ i, _)) = _
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_intCast,← C_mul']
  exact C_mul_monomial.symm
theorem gridIndependent (t : Finset (I →₀ ℕ)) :
    LinearIndependent ℚ (gridTerm L t) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c e i
  rw [Fintype.sum_prod_type] at e
  have v := congrArg (fun P : MvPolynomial I K => P.coeff i.1.val) e
  simp only [coeff_sum,coeff_smul,gridTerm,coeff_monomial] at v
  rw [sum_eq_single i.1] at v
  · have z : ∑ j, c (i.1,j) • integralBasis L j = 0 := by
      apply L.val.injective
      rw [map_sum,map_zero]
      simpa [Algebra.smul_def] using v
    exact Fintype.linearIndependent_iff.mp (integralBasis L).linearIndependent _ z i.2
  · intro j _ ne
    simp [show j.val ≠ i.1.val from fun h => ne (Subtype.ext h)]
  simp
