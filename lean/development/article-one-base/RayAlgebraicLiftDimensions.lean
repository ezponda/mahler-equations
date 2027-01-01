import RayActualAlgebraicPullback

/-! Independence of the numerical relation rows is preserved by
regular algebraic lifting. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped BigOperators Topology Matrix

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable def rayGermAlgebraicCoefficients {I : Type} [Fintype I] (ξ : I → ℂ) :
    let F := FractionRing (MvPolynomial I K)
    let L := FractionRing (rayAnalyticGermRing ξ)
    letI : Algebra F L := (rayGermFunctionField ξ).toAlgebra
    rayAlgebraicAnalyticRing ξ →+* algebraicClosure F L :=
  let F := FractionRing (MvPolynomial I K)
  let L := FractionRing (rayAnalyticGermRing ξ)
  letI : Algebra F L := (rayGermFunctionField ξ).toAlgebra
  ((algebraMap (rayAnalyticGermRing ξ) L).comp (rayAlgebraicAnalyticRing ξ).subtype).codRestrict
    (algebraicClosure F L).toSubring (fun c => c.property)

theorem rayLiftedNumericalRelationRows {I S L : Type} [Fintype I]
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    (ξ : I → ℂ) (u : Matrix S L K) (independent : LinearIndependent K u.row)
    (value : L → rayAnalyticGermRing ξ)
    (lift : ∀ i : S, ∃ V : Matrix L L (rayAlgebraicAnalyticRing ξ),
      V.map ((rayAnalyticGermAtPoint ξ).comp (rayAlgebraicAnalyticRing ξ).subtype) = 1 ∧
      rayAuxiliaryForm (fun j => Germ.ofFun (fun _ => embed (u i j)))
        (V.map (rayAlgebraicGermEmbedding ξ)) (fun k => (value k : Germ (𝓝 ξ) ℂ)) = 0) :
    let F := FractionRing (MvPolynomial I K)
    let E := FractionRing (rayAnalyticGermRing ξ)
    letI : Algebra F E := (rayGermFunctionField ξ).toAlgebra
    let A := algebraicClosure F E
    ∃ B : Matrix S L A, LinearIndependent A B.row ∧
      ∀ i, ∑ j, (B i j : E) * algebraMap (rayAnalyticGermRing ξ) E (value j) = 0 := by
  classical
  dsimp only
  let F := FractionRing (MvPolynomial I K)
  let E := FractionRing (rayAnalyticGermRing ξ)
  letI : Algebra F E := (rayGermFunctionField ξ).toAlgebra
  let A := algebraicClosure F E
  let e : rayAlgebraicAnalyticRing ξ →+* A := rayGermAlgebraicCoefficients ξ
  let iG := rayAlgebraicGermEmbedding ξ
  let cG := rayAlgebraicGermConst ξ
  let σ := (rayAnalyticGermAtPoint ξ).comp (rayAlgebraicAnalyticRing ξ).subtype
  choose V spec zero using lift
  let res : Matrix S L (rayAlgebraicAnalyticRing ξ) :=
    fun i j => ((fun k => cG (u i k)) ᵥ* V i) j
  have res_def (i : S) (j : L) : res i j = ((fun k => cG (u i k)) ᵥ* V i) j := rfl
  have specialize : res.map σ = u.map embed := by
    ext i j
    rw [Matrix.map_apply, res_def]
    change σ (((fun k => cG (u i k)) ᵥ* V i) j) = _
    have component :
        σ (((fun k => cG (u i k)) ᵥ* V i) j) =
          ((fun k => σ (cG (u i k))) ᵥ* (V i).map σ) j := by
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply]
    rw [component, spec i, Matrix.vecMul_one]
    exact rayAlgebraicGermConst_value ξ (u i j)
  refine ⟨res.map e, rayLiftedRows_independent ξ u independent res specialize e, ?_⟩
  intro i
  have expanded :
      ∑ j, iG (res i j) * (value j : Germ (𝓝 ξ) ℂ) =
        rayAuxiliaryForm (fun j => Germ.ofFun (fun _ => embed (u i j)))
          ((V i).map iG) (fun j => (value j : Germ (𝓝 ξ) ℂ)) := by
    unfold rayAuxiliaryForm
    rw [Matrix.dotProduct_mulVec]
    change (∑ j, iG (res i j) * (value j : Germ (𝓝 ξ) ℂ)) = _
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [res_def]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    change Germ.ofFun (fun z => eval₂ embed z (MvPolynomial.C (u i k))) =
      Germ.ofFun (fun _ => embed (u i k))
    exact congrArg Germ.ofFun (funext fun z => eval₂_C _ _ _)
  rw [zero i] at expanded
  let G := rayAnalyticGermRing ξ
  let R := rayAlgebraicAnalyticRing ξ
  let terms (j : L) : G := (res i j).val * value j
  have identity : ∑ j, terms j = 0 := by
    apply Subtype.val_injective
    change G.subtype (∑ j, terms j) = G.subtype 0
    rw [map_sum, map_zero]
    simp only [terms, map_mul]
    exact expanded
  have evaluated := congrArg (algebraMap G E) identity
  rw [map_sum, map_zero] at evaluated
  change (∑ j, (algebraMap G E (res i j).val) * algebraMap G E (value j)) = 0
  simpa only [terms, map_mul] using evaluated


end ArticleI.Manuscript
