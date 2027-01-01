import ArticleOne.I4DescensoCompletion
import Exact.Targets
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace I4Descenso
open NumberField
open scoped Valued
noncomputable section

variable {K₀ : Type} [Field K₀] [NumberField K₀]

/-- Algebraic closure of the actual adic completion at a finite place. -/
def FiniteAlgebraic (v : FinitePlace K₀) :=
  AlgebraicClosure (v.maximalIdeal.adicCompletion K₀)

instance finiteAlgebraicField (v : FinitePlace K₀) : Field (FiniteAlgebraic v) := by
  unfold FiniteAlgebraic
  infer_instance

instance finiteAlgebraicNorm (v : FinitePlace K₀) : NormedField (FiniteAlgebraic v) :=
  spectralNorm.normedField (v.maximalIdeal.adicCompletion K₀)
    (AlgebraicClosure (v.maximalIdeal.adicCompletion K₀))

def finiteAlgebraicInclusion (v : FinitePlace K₀) :
    completion K₀ (.inr v) →+* FiniteAlgebraic v :=
  algebraMap (v.maximalIdeal.adicCompletion K₀) (AlgebraicClosure (v.maximalIdeal.adicCompletion K₀))

theorem norm_finiteAlgebraicInclusion (v : FinitePlace K₀)
    (x : completion K₀ (.inr v)) : ‖finiteAlgebraicInclusion v x‖ = ‖x‖ := by
  let L := v.maximalIdeal.adicCompletion K₀
  change spectralNorm L (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L) x) = ‖(x : L)‖
  exact spectralNorm_extends (K := L) (L := AlgebraicClosure L) x

abbrev FiniteEvaluationField (v : FinitePlace K₀) :=
  UniformSpace.Completion (FiniteAlgebraic v)

def finiteInclusion (v : FinitePlace K₀) :
    completion K₀ (.inr v) →+* FiniteEvaluationField v :=
  UniformSpace.Completion.coeRingHom.comp (finiteAlgebraicInclusion v)

theorem norm_finiteInclusion (v : FinitePlace K₀) (x : completion K₀ (.inr v)) :
    ‖finiteInclusion v x‖ = ‖x‖ := by
  change ‖(finiteAlgebraicInclusion v x : FiniteEvaluationField v)‖ = ‖x‖
  rw [UniformSpace.Completion.norm_coe, norm_finiteAlgebraicInclusion]

theorem extendCoefficientEmbedding {E : Type*} [Field E] [IsAlgClosed E]
    (j : K₀ →+* ArticleI.K) (φ : K₀ →+* E) :
    ∃ σ : ArticleI.K →+* E, σ.comp j = φ := by
  let _ := j.toAlgebra
  let _ := φ.toAlgebra
  let _ : IsScalarTower ℚ K₀ ArticleI.K := IsScalarTower.of_algebraMap_eq fun q =>
    (map_ratCast j q).symm
  let _ : Algebra.IsAlgebraic K₀ ArticleI.K :=
    ⟨fun x => ((Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top (A := K₀)).isAlgebraic⟩
  let σ : ArticleI.K →ₐ[K₀] E := IsAlgClosed.lift
  exact ⟨σ.toRingHom,RingHom.ext fun x => σ.commutes x⟩

theorem finiteCoefficientEmbedding (v : FinitePlace K₀) (j : K₀ →+* ArticleI.K) :
    ∃ σ : ArticleI.K →+* FiniteEvaluationField v,
      σ.comp j = (finiteInclusion v).comp (completionEmbedding (.inr v)) := by
  let _ : IsAlgClosed (FiniteAlgebraic v) := by unfold FiniteAlgebraic; infer_instance
  obtain ⟨τ,hτ⟩ := extendCoefficientEmbedding j
    ((finiteAlgebraicInclusion v).comp (completionEmbedding (.inr v)))
  exact ⟨UniformSpace.Completion.coeRingHom.comp τ,by rw [RingHom.comp_assoc,hτ,← RingHom.comp_assoc]; rfl⟩

end
end I4Descenso
