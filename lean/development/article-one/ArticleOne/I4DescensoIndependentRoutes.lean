import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseMarkedA2
import ArticleOne.I4DescensoFunctionalSpecialization

/-! Theorem A(2) via descent and specialization at infinitely many
reciprocals, in the types of the printed interface. -/

namespace I4Descenso.IndependentRoutes
open ArticleI MvPolynomial
open scoped Classical
noncomputable section

private theorem functionEval_eq_formalEval {I : Type} (f : I → Series) :
    functionEval f = Functional.formalEval f := by
  apply MvPolynomial.ringHom_ext
  · intro p
    simpa [functionEval,Functional.formalEval] using polyCoeff_coe p
  · intro i
    simp [functionEval,Functional.formalEval]

/-- Recover the Article I functional degree from the marked independence
of a class basis at infinitely many reciprocals. -/
theorem functionalDegree [ExternalInput.Evertse] {I : Type} [Fintype I] (f : I → Series)
    (sol : ∀ i, ∃ S, SolutionOn S (f i)) :
    R1.functionalDegree f = (classRank f : Cardinal) := by
  apply R1.functionalDegree_eq f
  intro J _ a li
  apply (injective_iff_map_eq_zero _).mpr
  intro P vanishes
  rw [functionEval_eq_formalEval] at vanishes
  exact Functional.noPolynomialRelation (f ∘ a) (fun j => sol (a j)) li embed 0
    (D := 1) one_ne_zero P vanishes

/-- Same signature as the printed varying-alphabet reciprocal theorem. -/
theorem varyingReciprocal [ExternalInput.Evertse] {I : Type} [Fintype I] {b : ℕ} (hb : 2 ≤ b) (f : I → Series)
    (sol : ∀ i, ∃ S, SolutionOn S (f i)) : I4Base.Conclusion f (1 / (b : K)) :=
  ⟨I4Base.PrintedMark.specializesReciprocal hb sol, functionalDegree f sol⟩

/-- Theorem A(2), using only the arithmetic route for both conjuncts. -/
theorem second [ExternalInput.Evertse] : I4Base.A2 :=
  fun S _ _ hb _ _ f sol => varyingReciprocal hb f (fun i => ⟨S,sol i⟩)

end
end I4Descenso.IndependentRoutes
