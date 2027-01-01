import RayAlgebraicLiftMatrix
import RayCertifiedChartData
import RayLiftedRows

/-! The lifted relation at the prescribed point has regular
algebraic coefficients. Its germ specialization is the original
numerical coefficient row. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem rayActualAlgebraicPullback {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (x R : ∀ i, J i → Series)
    (A : ∀ i, Matrix (J i) (J i) K) (unit : ∀ i, Function.Bijective (A i).mulVec)
    (conv : ∀ i j, Converges (x i j)) (rhs : ∀ i j, AllowedRHS (R i j))
    (eqs : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l))
    (α : K) (inside : InDisc α) (s d : I → ℕ)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0)
    (B : ∀ i, Matrix (Option (J i)) (Option (J i)) (RayOrbitRing q α))
    (r : ∀ i, ℕ → J i → K)
    (values : ∀ i t j, HasSum (term (R i j) (embed (α^(q i^t)))) (embed (r i t j)))
    (numeric : ∀ i s, (B i).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      (homogeneousRayMatrix (A i) (r i (s i))).map embed) :
    let S := Σ i, Option (J i)
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let ξ := rayBlockOrbitPoint q α 0
    let ξ₁ := rayBlockOrbitPoint q α s
    let R₀ (z : I → ℂ) := rayMonomialMatrix w d (rayAnalyticBlockMatrix q R A z s)
      (rayAnalyticBlockMatrix_weight q R A z s)
    ∀ (φ : (I → ℂ) → ℂ) (Ψ : (I → ℂ) → Matrix S S ℂ)
      (wt : ∀ z, RayWeightPreserving w (Ψ z)) (G : Matrix L L K) (τ : L → K),
      RayAnalyticMatrixChart ξ₁ φ Ψ →
      let N (z : I → ℂ) := G.map embed * rayMonomialMatrix w d (Ψ z) (wt z)
      N ξ₁ = R₀ ξ →
      (∀ᶠ z in 𝓝 ξ₁, rayAuxiliaryForm (embed ∘ τ) (N z) (rayAnalyticBlockMonomials x z d) = 0) →
      let g := rayAlgebraicGermEmbedding ξ
      let special := (rayAnalyticGermAtPoint ξ).comp (rayAlgebraicAnalyticRing ξ).subtype
      ∃ V : Matrix L L (rayAlgebraicAnalyticRing ξ),
        V.map special = 1 ∧
        rayAuxiliaryForm (fun i => Germ.ofFun (fun _ => embed (τ i))) (V.map g)
          (fun i => Germ.ofFun (fun z => rayAnalyticBlockMonomials x z d i)) = 0 := by
  dsimp only
  intro φ Ψ wt G τ chart normal vanish
  let ξ := rayBlockOrbitPoint q α 0
  let ξ₁ := rayBlockOrbitPoint q α s
  let S := Σ i, Option (J i)
  let w := rayBlockWeight (J := fun i => Option (J i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  let N (z : I → ℂ) := G.map embed * rayMonomialMatrix w d (Ψ z) (wt z)
  let R₀ (z : I → ℂ) := rayMonomialMatrix w d (rayAnalyticBlockMatrix q R A z s)
    (rayAnalyticBlockMatrix_weight q R A z s)
  let e := rayAlgebraicGermEmbedding ξ
  let shift := rayCoordinateAdvance q s
  have move : shift ξ = ξ₁ := by
    change rayCoordinateAdvance q s (rayBlockOrbitPoint q α 0) = rayBlockOrbitPoint q α s
    rw [rayCoordinateAdvance_point, zero_add]
  have atChart : RayAnalyticMatrixChart (shift ξ) φ Ψ := move.symm ▸ chart
  obtain ⟨V, readV⟩ := rayAlgebraicChartMatrix q s (fun i => by have := hq i; omega) ξ
    atChart.polynomial atChart.nonzero φ atChart.analytic atChart.root atChart.denominator atChart.regular
    atChart.numerator Ψ atChart.formula
  obtain ⟨Vm, readVm⟩ := rayAlgebraicGermMonomial ξ w d (Ψ ∘ shift) (fun z => wt (shift z)) V readV
  let C := G.map (rayAlgebraicGermConst ξ)
  have readC : C.map e = fun i j => Germ.ofFun (fun _ => embed (G i j)) := by
    ext i j
    change Germ.ofFun (fun z => eval₂ embed z (MvPolynomial.C (G i j))) = _
    apply congrArg Germ.ofFun
    funext z
    exact eval₂_C _ _ _
  let M i := rayRegularOrbitIterate q α i (B i)
  let Rblock := (rayRegularBlockMatrix M s).map (rayOrbitAlgebraicGerms q 0 α)
  have rb := rayOrbitAlgebraicGerms_block q hq α inside separates R A rhs B r values numeric 0 s
  obtain ⟨Rm, readRm⟩ := rayAlgebraicGermMonomial ξ w d (fun z => rayAnalyticBlockMatrix q R A z s)
    (fun z => rayAnalyticBlockMatrix_weight q R A z s) Rblock rb
  have readN : (C*Vm).map e =
      (fun i j => Germ.ofFun (fun z => N (shift z) i j)) := by
    rw [Matrix.map_mul, readC, readVm]
    let m (z : I → ℂ) := rayMonomialMatrix w d (Ψ (shift z)) (wt (shift z))
    let B₀ : Matrix L L ((I → ℂ) → ℂ) := fun i j _ => embed (G i j)
    let B₁ : Matrix L L ((I → ℂ) → ℂ) := fun i j z => m z i j
    let g : ((I → ℂ) → ℂ) →+* Germ (𝓝 ξ) ℂ := Germ.coeRingHom _
    change B₀.map g * B₁.map g = _
    rw [← Matrix.map_mul]
    ext i j
    apply congrArg Germ.ofFun
    funext z
    let ev : ((I → ℂ) → ℂ) →+* ℂ := Pi.evalRingHom _ z
    change ((B₀*B₁).map ev) i j = _
    rw [Matrix.map_mul]
    rfl
  have units (z : I → ℂ) : IsUnit (R₀ z) := rayMonomialMatrix_isUnit w d _ _
    (rayAnalyticBlockMatrix_isUnit q R A unit z s)
  have normal' : N (shift ξ) = R₀ ξ := by rw [move]; exact normal
  obtain ⟨V', readV', special⟩ :=
    rayAlgebraicLiftMatrix ξ (N ∘ shift) R₀ (C*Vm) Rm readN readRm normal' units
  obtain ⟨_, lift⟩ := rayNormalizedForm_pullback q hq x R A unit conv
    (fun i j => rhsConverges (rhs i j)) eqs α inside s d τ N normal vanish
  refine ⟨V', special, ?_⟩
  rw [readV']
  let r (z : I → ℂ) := N (shift z) * (R₀ z)⁻¹
  let T (z : I → ℂ) := rayAnalyticBlockMonomials x z d
  let g : ((I → ℂ) → ℂ) →+* Germ (𝓝 ξ) ℂ := Germ.coeRingHom _
  let U : Matrix L L ((I → ℂ) → ℂ) := fun i j z => r z i j
  let V (i : L) (z : I → ℂ) := T z i
  let row (i : L) (_ : I → ℂ) := embed (τ i)
  change rayAuxiliaryForm (fun i => g (row i)) (U.map g) (fun i => g (V i)) = 0
  have pointwise : g (rayAuxiliaryForm row U V) =
      rayAuxiliaryForm (fun i => g (row i)) (U.map g) (fun i => g (V i)) := by
    simp [rayAuxiliaryForm, dotProduct, Matrix.mulVec, map_sum, map_mul, Matrix.map_apply]
  rw [← pointwise]
  have read : rayAuxiliaryForm row U V = fun z => rayAuxiliaryForm (embed ∘ τ) (r z) (T z) := by
    funext z
    let evalZ : ((I → ℂ) → ℂ) →+* ℂ := Pi.evalRingHom _ z
    change evalZ (rayAuxiliaryForm row U V) = _
    simp [rayAuxiliaryForm, dotProduct, Matrix.mulVec, map_sum, map_mul, evalZ, row, U, V]
    rfl
  rw [read]
  exact Germ.coe_eq.mpr lift

end ArticleI.Manuscript
