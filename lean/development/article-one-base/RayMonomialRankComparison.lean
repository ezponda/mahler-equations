import RayAlgebraicLiftDimensions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The finite monomial rank over algebraic germs is at most the
numerical rank, by lifting a basis of the numerical relations. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 120000
set_option linter.style.haveILetI false

theorem rayMonomialRankComparison {I L : Type} [Fintype I] [Fintype L] [DecidableEq L]
    (ξ : I → ℂ) (numerical : L → ℂ) (value : L → rayAnalyticGermRing ξ)
    (lift : ∀ τ : L → K, dotProduct (embed ∘ τ) numerical = 0 →
      ∃ V : Matrix L L (rayAlgebraicAnalyticRing ξ),
        V.map ((rayAnalyticGermAtPoint ξ).comp (rayAlgebraicAnalyticRing ξ).subtype) = 1 ∧
        rayAuxiliaryForm (fun i => Germ.ofFun (fun _ => embed (τ i)))
          (V.map (rayAlgebraicGermEmbedding ξ)) (fun k => (value k : Germ (𝓝 ξ) ℂ)) = 0) :
    let F := FractionRing (MvPolynomial I K)
    let E := FractionRing (rayAnalyticGermRing ξ)
    letI : Algebra F E := (rayGermFunctionField ξ).toAlgebra
    let A := algebraicClosure F E
    letI : Algebra A E := A.toAlgebra
    Module.finrank A (Submodule.span A (Set.range fun j => algebraMap (rayAnalyticGermRing ξ) E (value j))) ≤
      Module.finrank K (Submodule.span K (Set.range numerical)) := by
  classical
  dsimp only
  let F := FractionRing (MvPolynomial I K)
  let E := FractionRing (rayAnalyticGermRing ξ)
  letI : Algebra F E := (rayGermFunctionField ξ).toAlgebra
  let A := algebraicClosure F E
  letI : Algebra A E := A.toAlgebra
  let y (j : L) := algebraMap (rayAnalyticGermRing ξ) E (value j)
  let f := Fintype.linearCombination K numerical
  let g := Fintype.linearCombination A y
  let n := Module.finrank K f.ker
  let u : Matrix (Fin n) L K := fun i => (Module.finBasis K f.ker i).val
  have independent : LinearIndependent K u.row := by
    change LinearIndependent K (f.ker.subtype ∘ Module.finBasis K f.ker)
    exact (Module.finBasis K f.ker).linearIndependent.map' f.ker.subtype (by simp)
  have every (i : Fin n) : dotProduct (embed ∘ u.row i) numerical = 0 := by
    have h := (Module.finBasis K f.ker i).property
    change f (u.row i) = 0 at h
    simpa only [f, Fintype.linearCombination_apply, dotProduct, Function.comp_apply,
      Algebra.smul_def, show (algebraMap K ℂ) = embed from rfl] using h
  obtain ⟨B, indB, relB⟩ := rayLiftedNumericalRelationRows ξ u independent value
    (fun i => lift (u.row i) (every i))
  have inKer (i : Fin n) : B.row i ∈ g.ker := by
    change g (B.row i) = 0
    rw [Fintype.linearCombination_apply]
    simp only [Algebra.smul_def]
    exact relB i
  let T (i : Fin n) : g.ker := ⟨B.row i, inKer i⟩
  have independentT : LinearIndependent A T := by
    apply LinearIndependent.of_comp g.ker.subtype
    exact indB
  have compare : n ≤ Module.finrank A g.ker := by
    simpa only [Fintype.card_fin] using independentT.fintype_card_le_finrank
  have dimsK := f.finrank_range_add_finrank_ker
  have dimsA := g.finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at dimsK dimsA
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at dimsK dimsA
  change Module.finrank A (Submodule.span A (Set.range y)) ≤ _
  rw [← Fintype.range_linearCombination, ← Fintype.range_linearCombination]
  change Module.finrank A g.range ≤ Module.finrank K f.range
  change Module.finrank K f.ker ≤ Module.finrank A g.ker at compare
  omega

end ArticleI.Manuscript
