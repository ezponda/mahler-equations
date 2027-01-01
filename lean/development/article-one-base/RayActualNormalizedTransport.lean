import RayActualMonomialEquation
import RayCertifiedNormalization

/-! The polynomial in the normalized orbit germ is evaluated on
the actual analytic monomial companion, with the original shift. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem rayOrbitAnalyticCoefficients_block {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (α : K) (inside : InDisc α)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0)
    (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K) (rhs : ∀ i j, AllowedRHS (R i j))
    (B : ∀ i, Matrix (Option (J i)) (Option (J i)) (RayOrbitRing q α))
    (r : ∀ i, ℕ → J i → K)
    (values : ∀ i t j, HasSum (term (R i j) (embed (α^(q i^t)))) (embed (r i t j)))
    (numeric : ∀ i s, (B i).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      (homogeneousRayMatrix (A i) (r i (s i))).map embed)
    (s d : I → ℕ) (φ : (I → ℂ) → ℂ) :
    let M i := rayRegularOrbitIterate q α i (B i)
    ((rayRegularBlockMatrix M d).map (rayOrbitAnalyticCoefficients q s α φ)) =
      fun u v => Germ.ofFun (fun z => rayAnalyticBlockMatrix q R A z d u v) := by
  dsimp only
  apply Matrix.ext
  rintro ⟨i,u⟩ ⟨j,v⟩
  by_cases same : i = j
  · subst j
    rw [Matrix.map_apply, rayRegularBlockMatrix, Matrix.blockDiagonal'_apply_eq]
    refine (rayOrbitAnalyticCoefficients_iterate q hq α inside i separates (R i) (A i) (rhs i)
      (B i) (r i) (values i) (numeric i) s φ (d i) u v).trans ?_
    apply congrArg Germ.ofFun
    funext z
    rw [rayAnalyticBlockMatrix, Matrix.blockDiagonal'_apply_eq]
  · rw [Matrix.map_apply, rayRegularBlockMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ same, map_zero]
    change Germ.ofFun (fun _ => (0 : ℂ)) = _
    apply congrArg Germ.ofFun
    funext z
    rw [rayAnalyticBlockMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ same]

private noncomputable def rayGermAtRing {X : Type} [TopologicalSpace X] (x : X) :
    (X → ℂ) →+* Germ (𝓝 x) ℂ := Germ.coeRingHom _

/-- Ring evaluation of the monomial cocycle commutes with forming
germs, including multiplication by the fixed normalization. -/
theorem rayNormalizedMonomial_germ {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K)
    (x₀ : I → ℂ) (e d : I → ℕ) :
    let S := Σ i, Option (J i)
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let f := rayGermAtRing x₀
    let B : Matrix S S ((I → ℂ) → ℂ) := fun i j z => rayAnalyticBlockMatrix q R A z e i j
    let hB : RayWeightPreserving w B := fun i j ne => funext (fun z =>
      rayAnalyticBlockMatrix_weight q R A z e i j ne)
    let hG : RayWeightPreserving w (B.map f) := fun i j ne => by simp [Matrix.map_apply, hB i j ne]
    ∀ N : (I → ℂ) → Matrix L L ℂ,
      let N₀ : Matrix L L ((I → ℂ) → ℂ) := fun i j z => N z i j
      N₀.map f * rayMonomialMatrix w d (B.map f) hG =
        fun i j => Germ.ofFun (fun z => (N z * rayMonomialMatrix w d (rayAnalyticBlockMatrix q R A z e)
          (rayAnalyticBlockMatrix_weight q R A z e)) i j) := by
  dsimp only
  intro N
  let S := Σ i, Option (J i)
  let w := rayBlockWeight (J := fun i => Option (J i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  let B : Matrix S S ((I → ℂ) → ℂ) := fun i j z => rayAnalyticBlockMatrix q R A z e i j
  let hB : RayWeightPreserving w B := fun i j ne => funext (fun z =>
    rayAnalyticBlockMatrix_weight q R A z e i j ne)
  let N₀ : Matrix L L ((I → ℂ) → ℂ) := fun i j z => N z i j
  let f := rayGermAtRing x₀
  change N₀.map f * rayMonomialMatrix w d (B.map f) _ = _
  rw [← rayMonomialMatrix_map w d B hB f, ← Matrix.map_mul]
  ext i j
  change Germ.ofFun (fun z => (N₀ * rayMonomialMatrix w d B hB) i j z) = _
  apply congrArg Germ.ofFun
  funext z
  let ev : ((I → ℂ) → ℂ) →+* ℂ := Pi.evalRingHom _ z
  change ((N₀ * rayMonomialMatrix w d B hB).map ev) i j = _
  rw [Matrix.map_mul, rayMonomialMatrix_map w d B hB ev]
  rfl

end ArticleI.Manuscript
