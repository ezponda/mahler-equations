import RayAlgebraicLiftMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A family of lifted relation rows remains independent over the
coefficient field when its specialized rows are independent. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Matrix Topology

set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem rayIndependentRows_rightInverse {K I J : Type} [Field K]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (M : Matrix I J K)
    (independent : LinearIndependent K M.row) :
    ∃ B : Matrix J I K, M*B = 1 := by
  let f := M.vecMulLinear
  have inj : Function.Injective f := Matrix.vecMul_injective_iff.mpr independent
  obtain ⟨g, relation⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr inj)
  let B := LinearMap.toMatrixRight' g
  have evalB : B.vecMulLinear = g := LinearMap.toMatrixRight'.symm_apply_apply g
  refine ⟨B, Matrix.vecMul_injective ?_⟩
  funext x
  change x ᵥ* (M*B) = x ᵥ* (1 : Matrix I I K)
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_one]
  change B.vecMulLinear (f x) = _
  rw [evalB]
  exact DFunLike.congr_fun relation x

noncomputable def rayAlgebraicGermConst {I : Type} [Fintype I] (ξ : I → ℂ) :
    K →+* rayAlgebraicAnalyticRing ξ :=
  ((rayGermPolynomialRingHom ξ).codRestrict _ (rayGermPolynomialRingHom_algebraic ξ)).comp MvPolynomial.C

theorem rayAlgebraicGermConst_value {I : Type} [Fintype I] (ξ : I → ℂ) (a : K) :
    rayAnalyticGermAtPoint ξ (rayAlgebraicGermConst ξ a).val = embed a := by
  change MvPolynomial.eval₂ embed ξ (MvPolynomial.C a) = _
  exact eval₂_C _ _ _

theorem rayLiftedRows_independent {I S T E : Type} [Fintype I] [Field E]
    [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] (ξ : I → ℂ)
    (u : Matrix S T K) (independent : LinearIndependent K u.row)
    (v : Matrix S T (rayAlgebraicAnalyticRing ξ))
    (specialized : v.map ((rayAnalyticGermAtPoint ξ).comp (rayAlgebraicAnalyticRing ξ).subtype) =
      u.map embed)
    (e : rayAlgebraicAnalyticRing ξ →+* E) :
    LinearIndependent E (v.map e).row := by
  let C := rayAlgebraicGermConst ξ
  let σ := (rayAnalyticGermAtPoint ξ).comp (rayAlgebraicAnalyticRing ξ).subtype
  obtain ⟨B, right⟩ := rayIndependentRows_rightInverse u independent
  let D := B.map C
  have constant : D.map σ = B.map embed := by
    ext i j
    exact rayAlgebraicGermConst_value ξ (B i j)
  have evaluate : (v*D).map σ = 1 := by
    rw [Matrix.map_mul, specialized, constant, ← Matrix.map_mul, right]
    exact embed.mapMatrix.map_one
  have unit : IsUnit (v*D) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply rayAlgebraicAnalyticRing_unit ξ
    change σ (v*D).det ≠ 0
    rw [σ.map_det]
    change ((v*D).map σ).det ≠ 0
    rw [evaluate, Matrix.det_one]
    exact one_ne_zero
  have imageUnit : IsUnit ((v*D).map e) := unit.map e.mapMatrix
  apply Matrix.vecMul_injective_iff.mp
  intro x y he
  apply Matrix.vecMul_injective_iff_isUnit.mpr imageUnit
  change x ᵥ* ((v*D).map e) = y ᵥ* ((v*D).map e)
  change x ᵥ* v.map e = y ᵥ* v.map e at he
  rw [Matrix.map_mul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, he]

end ArticleI.Manuscript
