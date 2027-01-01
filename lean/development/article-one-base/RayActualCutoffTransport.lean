import RayActualNormalizedTransport
import RayActualSaturatedIdeal

/-! The quotient cutoff becomes an actual vanishing analytic
polynomial near the selected anchor. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 3200000

private noncomputable def rayMatrixGerm {X S : Type} [TopologicalSpace X] (x : X) (F : X → Matrix S S ℂ) :
    Matrix S S (Germ (𝓝 x) ℂ) := fun i j => Germ.ofFun (fun w => F w i j)

private theorem rayMatrixGerm_mul {X S : Type} [TopologicalSpace X] [Fintype S]
    (x : X) (A B : X → Matrix S S ℂ) :
    rayMatrixGerm x A * rayMatrixGerm x B = rayMatrixGerm x (fun y => A y * B y) := by
  let e : (X → ℂ) →+* Germ (𝓝 x) ℂ := Germ.coeRingHom _
  let A' : Matrix S S (X → ℂ) := fun i j y => A y i j
  let B' : Matrix S S (X → ℂ) := fun i j y => B y i j
  change A'.map e * B'.map e = _
  rw [← Matrix.map_mul]
  ext i j
  apply congrArg Germ.ofFun
  funext y
  let ev : (X → ℂ) →+* ℂ := Pi.evalRingHom _ y
  change ((A'*B').map ev) i j = _
  rw [Matrix.map_mul]
  rfl

theorem rayOrbitAnalyticCoefficients_const {I : Type} [Fintype I]
    (q s d : I → ℕ) (α : K) (φ : (I → ℂ) → ℂ) (a : K) :
    rayOrbitAnalyticCoefficients q s α φ (rayAdvanceRegular q d α (rayOrbitConstant q α a)) =
      Germ.ofFun (fun _ => embed a) := by
  exact (rayOrbitBranchAnalytic_polynomial q s d α φ (C a)).trans
    (congrArg Germ.ofFun (funext fun z => eval₂_C _ _ _))

theorem rayCertifiedActualCutoff {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (α : K) (k : ℕ → I → ℕ) (t₀ t : ℕ)
    (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K)
    (M : ∀ i, ℕ → Matrix (Option (J i)) (Option (J i)) (RayOrbitRing q α))
    (φ : (I → ℂ) → ℂ) (Ψ : (I → ℂ) → Matrix (Σ i, Option (J i)) (Σ i, Option (J i)) ℂ)
    (weightΨ : ∀ z, RayWeightPreserving rayBlockWeight (Ψ z))
    (d : I → ℕ) {U : Set ℕ} (hU : RayPiecewiseSyndetic U)
    (stable : let ev (v : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k v)
      let rows (v : ℕ) (ij : (Σ i, Option (J i)) × (Σ i, Option (J i))) :=
        rayEvaluatedBlockTrajectory M (k v) ij.1 ij.2
      ∀ T ⊆ U, RayPiecewiseSyndetic T → orbitRelationIdeal ev rows T = orbitRelationIdeal ev rows U)
    (nonzero : ∀ D : MvPolynomial I K, D ≠ 0 → ∀ᶠ v : ℕ in atTop,
      eval₂ embed (rayBlockOrbitPoint q α (k v)) D ≠ 0) :
    let S := Σ i, Option (J i)
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let s := k t₀
    let x₀ := rayBlockOrbitPoint q α s
    let e := k t - s
    let coeff := rayOrbitAnalyticCoefficients q s α φ
    let ev (v : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k v)
    let block (v : ℕ) := rayEvaluatedBlockTrajectory M (k v)
    let weight (v : ℕ) : RayWeightPreserving w (block v) := rayBlockDiagonal_preservesDegree
      (fun i => (M i (k v i)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))
    let rows (v : ℕ) (ij : L × L) := rayMonomialMatrix w d (block v) (weight v) ij.1 ij.2
    let I₀ := rayAuxiliarySaturatedIdeal q α (orbitRelationIdeal ev rows U)
    (∀ Q ∈ orbitRelationIdeal ev (fun v (ij : S × S) => block v ij.1 ij.2) U,
      eval₂Hom (coeff.comp (rayAdvanceRegular q e α))
        (fun ij => (rayMatrixGerm x₀ Ψ * (rayRegularBlockMatrix M e).map coeff) ij.1 ij.2) Q = 0) →
    (rayRegularBlockMatrix M e).map coeff = rayMatrixGerm x₀ (fun z => rayAnalyticBlockMatrix q R A z e) →
    ∀ (gauge : Matrix L L K) (P : MvPolynomial (L × L) (MvPolynomial I K)),
      rayAuxiliaryQuotientMap (rayAuxiliaryGaugeIdeal gauge I₀) P = 0 →
      ∀ᶠ z in 𝓝 x₀,
        let z' := rayCoordinateAdvance q e z
        let Y := (gauge.map embed * rayMonomialMatrix w d (Ψ z) (weightΨ z)) *
          rayMonomialMatrix w d (rayAnalyticBlockMatrix q R A z e)
            (rayAnalyticBlockMatrix_weight q R A z e)
        eval₂Hom (eval₂Hom embed z') (fun ij => Y ij.1 ij.2) P = 0 := by
  dsimp only
  intro transport identified gauge P cutoff
  let S := Σ i, Option (J i)
  let w := rayBlockWeight (J := fun i => Option (J i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  let s := k t₀
  let x₀ := rayBlockOrbitPoint q α s
  let e := k t - s
  let coeff := rayOrbitAnalyticCoefficients q s α φ
  let ev (v : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k v)
  let block (v : ℕ) := rayEvaluatedBlockTrajectory M (k v)
  let weight (v : ℕ) : RayWeightPreserving w (block v) := rayBlockDiagonal_preservesDegree
      (fun i => (M i (k v i)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))
  let rows (v : ℕ) (ij : L × L) := rayMonomialMatrix w d (block v) (weight v) ij.1 ij.2
  let I₀ := rayAuxiliarySaturatedIdeal q α (orbitRelationIdeal ev rows U)
  let shift := coeff.comp (rayAdvanceRegular q e α)
  let F (z : I → ℂ) := rayAnalyticBlockMatrix q R A z e
  let wtF (z : I → ℂ) : RayWeightPreserving w (F z) := rayAnalyticBlockMatrix_weight q R A z e
  let Y (z : I → ℂ) := (gauge.map embed * rayMonomialMatrix w d (Ψ z) (weightΨ z)) *
    rayMonomialMatrix w d (F z) (wtF z)
  let G := rayMatrixGerm x₀ Ψ * (rayRegularBlockMatrix M e).map coeff
  obtain ⟨wt, zero⟩ := rayCertifiedMonomialNormalize_transport w d q α k block weight hU I₀
    gauge P shift G stable nonzero (fun Q hQ => hQ) transport cutoff
  have Gr : G = rayMatrixGerm x₀ (fun z => Ψ z * F z) := by
    change _ = _ at identified
    change rayMatrixGerm x₀ Ψ * _ = _
    rw [identified, rayMatrixGerm_mul]
  let ringGerm : ((I → ℂ) → ℂ) →+* Germ (𝓝 x₀) ℂ := Germ.coeRingHom _
  let BP : Matrix S S ((I → ℂ) → ℂ) := fun i j z => (Ψ z * F z) i j
  let wtBP : RayWeightPreserving w BP := fun i j ne =>
    funext fun z => RayWeightPreserving.mul (weightΨ z) (wtF z) i j ne
  let H : Matrix L L ((I → ℂ) → ℂ) := fun i j _ => embed (gauge i j)
  have matrix : (gauge.map (shift.comp (rayOrbitConstant q α))) * rayMonomialMatrix w d G wt =
      rayMatrixGerm x₀ Y := by
    have coeffRead : gauge.map (shift.comp (rayOrbitConstant q α)) = H.map ringGerm := by
      ext i j
      exact rayOrbitAnalyticCoefficients_const q s e α φ (gauge i j)
    have gRead : G = BP.map ringGerm := Gr
    have gMonomial : rayMonomialMatrix w d G wt = (rayMonomialMatrix w d BP wtBP).map ringGerm := by
      rw [rayMonomialMatrix_map w d BP wtBP ringGerm]
      congr
    rw [coeffRead, gMonomial, ← Matrix.map_mul]
    ext i j
    apply congrArg Germ.ofFun
    funext z
    let atZ : ((I → ℂ) → ℂ) →+* ℂ := Pi.evalRingHom _ z
    change ((H * rayMonomialMatrix w d BP wtBP).map atZ) i j = _
    rw [Matrix.map_mul, rayMonomialMatrix_map w d BP wtBP atZ]
    change (gauge.map embed * rayMonomialMatrix w d (Ψ z * F z) _) i j = _
    exact congrArg (fun Q : Matrix L L ℂ => Q i j) <| calc
      _ = gauge.map embed * (rayMonomialMatrix w d (Ψ z) (weightΨ z) *
          rayMonomialMatrix w d (F z) (wtF z)) :=
        congrArg (fun Q : Matrix L L ℂ => gauge.map embed * Q)
          (rayMonomialMatrix_mul w d (Ψ z) (F z) (weightΨ z) (wtF z))
      _ = Y z := (mul_assoc _ _ _).symm
  change eval₂Hom (shift.comp (algebraMap (MvPolynomial I K) (RayOrbitRing q α)))
    (fun ij => ((gauge.map (shift.comp (rayOrbitConstant q α))) * rayMonomialMatrix w d G wt) ij.1 ij.2) P = 0 at zero
  rw [matrix] at zero
  exact rayOrbitBranchAnalytic_bidegreeZero q s e α φ P (fun z ij => Y z ij.1 ij.2) zero

end ArticleI.Manuscript
