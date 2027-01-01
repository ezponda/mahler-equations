import RayOrbitAlgebraicGerms
import RayActualPullback

/-! Algebraic germs are preserved by the finite monomial
representation and by regular inversion at the prescribed point. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem rayAlgebraicGermEmbedding_injective {I : Type} [Fintype I] (ξ : I → ℂ) :
    Function.Injective (rayAlgebraicGermEmbedding ξ) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem rayAlgebraicGermMonomial {I S W : Type} [Fintype I] [Fintype S] [AddCommMonoid W]
    (ξ : I → ℂ) (w : S → W) (d : W)
    [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (B : (I → ℂ) → Matrix S S ℂ) (wt : ∀ z, RayWeightPreserving w (B z))
    (T : Matrix S S (rayAlgebraicAnalyticRing ξ))
    (read : T.map (rayAlgebraicGermEmbedding ξ) = fun i j => Germ.ofFun (fun z => B z i j)) :
    ∃ C : Matrix (RayGradeMonomials w d) (RayGradeMonomials w d) (rayAlgebraicAnalyticRing ξ),
      C.map (rayAlgebraicGermEmbedding ξ) =
        fun i j => Germ.ofFun (fun z => rayMonomialMatrix w d (B z) (wt z) i j) := by
  let e := rayAlgebraicGermEmbedding ξ
  have tWeight : RayWeightPreserving w T := by
    intro i j ne
    apply rayAlgebraicGermEmbedding_injective ξ
    change (T.map e) i j = e 0
    rw [read, map_zero]
    exact congrArg Germ.ofFun (funext fun z => wt z i j ne)
  refine ⟨rayMonomialMatrix w d T tWeight, ?_⟩
  let P : Matrix S S ((I → ℂ) → ℂ) := fun i j z => B z i j
  let wP : RayWeightPreserving w P := fun i j ne => funext fun z => wt z i j ne
  let g : ((I → ℂ) → ℂ) →+* Germ (𝓝 ξ) ℂ := Germ.coeRingHom _
  have compare : T.map e = P.map g := read
  have action :
      (rayMonomialMatrix w d T tWeight).map e =
        (rayMonomialMatrix w d P wP).map g := by
    rw [rayMonomialMatrix_map, rayMonomialMatrix_map]
    congr
  rw [action]
  ext i j
  apply congrArg Germ.ofFun
  funext z
  let ev : ((I → ℂ) → ℂ) →+* ℂ := Pi.evalRingHom _ z
  change ((rayMonomialMatrix w d P wP).map ev) i j = _
  rw [rayMonomialMatrix_map w d P wP ev]
  rfl

theorem rayAlgebraicGermMatrixUnit {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]
    (ξ : I → ℂ) (B : (I → ℂ) → Matrix S S ℂ) (T : Matrix S S (rayAlgebraicAnalyticRing ξ))
    (read : T.map (rayAlgebraicGermEmbedding ξ) = fun i j => Germ.ofFun (fun z => B z i j))
    (unit : IsUnit (B ξ)) :
    IsUnit T := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply rayAlgebraicAnalyticRing_unit ξ
  let σ := (rayAnalyticGermAtPoint ξ).comp (rayAlgebraicAnalyticRing ξ).subtype
  change σ T.det ≠ 0
  have atPoint : T.map σ = B ξ := by
    ext i j
    have coeff := congrFun (congrFun read i) j
    exact congrArg (rayGermAtPoint ξ) coeff
  rw [σ.map_det]
  change (T.map σ).det ≠ 0
  rw [atPoint]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero

theorem rayAlgebraicChartMatrix {I S : Type} [Fintype I]
    (q d : I → ℕ) (hq : ∀ i, 0 < q i) (ξ : I → ℂ) (P : Polynomial (MvPolynomial I K))
    (nonzero : P ≠ 0) (φ : (I → ℂ) → ℂ)
    (analytic : AnalyticAt ℂ φ (rayCoordinateAdvance q d ξ))
    (root : ∀ᶠ z in 𝓝 (rayCoordinateAdvance q d ξ),
      Polynomial.eval₂RingHom (eval₂Hom embed z) (φ z) P = 0)
    (D : MvPolynomial I K) (unit : eval₂ embed (rayCoordinateAdvance q d ξ) D ≠ 0)
    (B : Matrix S S (Polynomial (MvPolynomial I K))) (Ψ : (I → ℂ) → Matrix S S ℂ)
    (chart : ∀ᶠ z in 𝓝 (rayCoordinateAdvance q d ξ), Ψ z =
      (eval₂ embed z D)⁻¹ • B.map (Polynomial.eval₂RingHom (eval₂Hom embed z) (φ z))) :
    ∃ T : Matrix S S (rayAlgebraicAnalyticRing ξ), T.map (rayAlgebraicGermEmbedding ξ) =
      fun i j => Germ.ofFun (fun z => Ψ (rayCoordinateAdvance q d z) i j) := by
  classical
  choose T valid using fun i j => rayAlgebraicChartEntry q d hq ξ P nonzero φ analytic root D unit (B i j)
  refine ⟨T, ?_⟩
  ext i j
  refine (valid i j).trans (Germ.coe_eq.mpr ?_)
  filter_upwards [(rayCoordinateAdvance_continuous q d).continuousAt.eventually chart] with z eq
  exact (congrFun (congrFun eq i) j).symm

end ArticleI.Manuscript
