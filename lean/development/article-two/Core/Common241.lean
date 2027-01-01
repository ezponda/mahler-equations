import Core.Aux241
noncomputable section
namespace II241
open II119 II154 Polynomial Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {C S : Type} [Field C] [Algebra (ZMod l) C] [CharP C l]
    [IsAlgClosed C] [Algebra.IsAlgebraic (ZMod l) C] [Fintype S]

variable (P Q : S → Polynomial (base l j))
theorem common (b : S → Σ i, G i) (x : S → ℕ) (h : ∀ i, II106.valid l q (x i))
    (p : ∀ i, (P i).Monic) (s : ∀ i, (Q i).Monic)
    (unit : ∀ i, IsUnit ((P i).coeff 0))
    (nil : ∀ i, (Q i).map (residue l j) = X^(Q i).natDegree) (J : ℕ) :
    ∃ d : Pair l j (tags x K h b) J, (∀ i, P i ∣ d.P) ∧ (∀ i, Q i ∣ d.Q) := by
  let D := (X-1 : Polynomial (base l j))^(J+1) * ∏ i, P i
  let E := (X : Polynomial (base l j))^(J+1) * ∏ i, Q i
  have dm : D.Monic := by
    apply Monic.mul _ (monic_prod_of_monic _ _ (fun i _ => p i))
    simpa using (monic_X_sub_C (1 : base l j)).pow (J+1)
  have em : E.Monic := (monic_X_pow _).mul (monic_prod_of_monic _ _ (fun i _ => s i))
  have U : IsUnit (D.coeff 0) := by
    have H (i : S) : IsUnit (constantCoeff (P i)) := unit i
    rw [← constantCoeff_apply]
    unfold D
    rw [map_mul,map_pow,map_prod]
    apply IsUnit.mul
    · apply IsUnit.pow; simp
    suffices ∀ U : Finset S, IsUnit (∏ i ∈ U, constantCoeff (P i)) from this _
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih => rw [prod_insert hi]; exact (H i).mul ih
  have N : E.map (residue l j) = X^E.natDegree := by
    have eq : E.map (residue l j) = X^((J+1) + ∑ i, (Q i).natDegree) := by
      simp only [E,Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_prod,nil,pow_add,Finset.prod_pow_eq_pow_sum]
    have deg := congrArg natDegree eq
    rw [em.natDegree_map,natDegree_X_pow] at deg
    exact eq.trans (congrArg (fun r => X^r) deg.symm)
  refine ⟨⟨D,E,dm,em,U,N,?_,?_⟩,fun i => dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) _,
    fun i => dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) _⟩
  · intro y hy
    have : y = 1 := by
      rcases mem_insert.mp hy with rfl|hy
      · rfl
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact congrArg Prod.fst (show z.1.2.val = (1,0) from z.1.2.property)
    simp [this,D,Polynomial.map_mul]
  · intro y hy
    have : y = 0 := by
      rcases mem_insert.mp hy with rfl|hy
      · rfl
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact congrArg Prod.snd (show z.1.2.val = (1,0) from z.1.2.property)
    simp [this,E,Polynomial.map_mul]
end II241
