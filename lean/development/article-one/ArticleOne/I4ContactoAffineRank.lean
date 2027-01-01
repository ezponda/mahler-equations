import ArticleOne.I4ContactoAffineNonvanishing
import ArticleOne.I4DescensoPlaceRank
open ArticleI Finset MvPolynomial
open scoped Classical
namespace I4Contacto.AffineClassBasis
noncomputable section

variable {F I : Type} [NormedField F] [CompleteSpace F] [Fintype I]

theorem evaluatedRankAndIdeal {f : I → Series} {α : K} {B : Finset I}
    (A : AffineClassBasis f α B) (φ : K →+* F) (y : I → F)
    (value : ∀ i, HasSum (I4Descenso.Specialization.term φ (f i) (φ α)) (y i))
    (absolute : ∀ i, Summable (fun n => ‖placeTerm φ (φ α) (f i) n‖))
    (independent : let _ := φ.toAlgebra; AlgebraicIndependent K (fun j : ↥B => y j.val)) :
    I4Descenso.Specialization.RankAndIdeal φ f α y := by
  let : Algebra K F := φ.toAlgebra
  have span : Submodule.span K (Set.range ((cl ∘ f) ∘ (Subtype.val : ↥B → I))) =
      Submodule.span K (Set.range (cl ∘ f)) := by
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨j.val,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change cl (f i) ∈ _
      rw [← A.class_eq i]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  constructor
  · rw [I4Descenso.Specialization.fieldReduction φ value (absoluteLinearValue φ absolute) Subtype.val span]
    change Algebra.trdeg K (IntermediateField.adjoin K (Set.range (fun j : ↥B => y j.val))) = _
    rw [independentDegree independent,classRank,← span]
    congr 1
    exact (finrank_span_eq_card A.independent).symm
  · have injective := algebraicIndependent_iff_injective_aeval.mp independent
    have e := A.substitutionKernel φ y value absolute
    rw [← e]
    ext P
    simp only [RingHom.mem_ker,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    change eval₂Hom φ y P = 0 ↔ A.substitute P = 0
    rw [← A.evaluatedSubstitute φ y value absolute]
    change aeval (fun j : ↥B => y j.val) (A.substitute P) = 0 ↔ _
    exact map_eq_zero_iff _ injective
