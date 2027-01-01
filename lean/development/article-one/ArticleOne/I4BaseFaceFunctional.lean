import ArticleOne.I4ContactoFixedOrderByGrlex
import ArticleOne.I4BaseRank
import ArticleOne.I4ContactoOrder

noncomputable section
namespace I4Base.PrintedFace
open ArticleI MvPolynomial
open scoped Classical Polynomial

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series}

omit [Fintype I] in
private theorem evaluateOption (f : I → Series) (P : MvPolynomial (Option I) K) :
    functionEval f (optionEquivRight K I P) = aeval (formalInputs f (fun _ => 0)) P := by
  let l := (functionEval f).comp (optionEquivRight K I).toRingHom
  have eq : l = (aeval (formalInputs f (fun _ => 0))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [l,functionEval,polyCoeff_coe,Polynomial.coe_C]
    · rintro (_|i)
      · simp [l,functionEval,polyCoeff_coe,formalInputs]
      · simp [l,functionEval,formalInputs]
  exact DFunLike.congr_fun eq P

/-- §4.1 rules out a relation with polynomial coefficients on any basis
of classes. The variable none represents z. -/
theorem functionEval_injective (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (ind : LinearIndependent K (cl ∘ f)) : Function.Injective (functionEval f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro Q null
  let E := optionEquivRight K I
  let P := E.symm Q
  have eq : E P = Q := E.apply_symm_apply _
  by_contra nz
  have pn : P ≠ 0 := by
    intro z
    apply nz
    rw [← eq,z,map_zero]
  have bounds : Degrees P.totalDegree P.totalDegree P := by
    intro a ha
    have le : a.degree ≤ P.totalDegree := le_totalDegree ha
    have e : a none ≤ a.degree := by
      by_cases n : a none = 0
      · simp [n]
      · exact Finset.single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr n)
    exact ⟨e.trans le,le.trans (Nat.le_add_right _ _)⟩
  obtain ⟨C,contact⟩ := I4Contacto.fixedorderByGrlexMinors hs I f sol ind P.totalDegree
  obtain ⟨n,_,nonzero⟩ := contact P.totalDegree P pn bounds
  rw [← evaluateOption,show optionEquivRight K I P = Q from eq,null,map_zero] at nonzero
  exact nonzero rfl

theorem functionalDegree (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) :
    R1.functionalDegree f = (classRank f : Cardinal) :=
  R1.functionalDegree_eq f fun _ _ a ind => functionEval_injective hs (fun j => sol (a j)) ind

end I4Base.PrintedFace
