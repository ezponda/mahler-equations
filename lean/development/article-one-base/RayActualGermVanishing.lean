import RayActualAnchorVanishing
import RayActualLineSelection

/-! The numerical relation implies vanishing of the normalized
holomorphic germ at the selected anchor. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem rayActualGermVanishing {I F : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Field F] [NumberField F]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (ι : F →+* K) (σ : F →ₐ[ℚ] ℂ) (embedAgree : σ.toRingHom = embed.comp ι)
    (b : ℕ) (hb : 2 ≤ b) (A₀ B₀ : ℝ) (hA : 1 ≤ A₀) (hB : 1 ≤ B₀) (e₀ : ℕ)
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (x R : ∀ i, J i → Series)
    (A : ∀ i, Matrix (J i) (J i) K)
    (conv : ∀ i j, Converges (x i j)) (rhs : ∀ i j, AllowedRHS (R i j))
    (eqs : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l))
    (k : I → ℕ → ℕ) (monotone : ∀ i, Monotone (k i)) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E) (t₀ : ℕ)
    {U W : Set ℕ} (hU : RayPiecewiseSyndetic U) (hW : RayPiecewiseSyndetic W) (sub : W ⊆ U)
    (ρ : ℝ) (ρpos : 0 < ρ) (small : ρ < 1)
    (Ψ : (I → ℂ) → Matrix (Σ i, Option (J i)) (Σ i, Option (J i)) ℂ)
    (weightΨ : ∀ z, RayWeightPreserving rayBlockWeight (Ψ z))
    (d : I → ℕ) :
    let S := Σ i, Option (J i)
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let α : K := 1/(b:K)
    let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (fun i => k i t)
    let s (i : I) := k i t₀
    let ξ := rayBlockOrbitPoint q α s
    (∀ i, ‖ξ i‖ < ρ) →
    (∀ i j, AnalyticAt ℂ (fun u => Ψ u i j) ξ) →
    ∀ (B : ∀ i, Matrix (Option (J i)) (Option (J i)) (RayOrbitRing q α))
      (r : ∀ i, ℕ → J i → K),
      (∀ i t j, HasSum (term (R i j) (embed (α^(q i^t)))) (embed (r i t j))) →
      (∀ i a, (B i).map (orbitRegularValue embed (rayBlockOrbitPoint q α) a) =
        (homogeneousRayMatrix (A i) (r i (a i))).map embed) →
      let M i := rayRegularOrbitIterate q α i (B i)
      let T (t : ℕ) := rayEvaluatedBlockTrajectory M (fun i => k i t)
      let wt (t : ℕ) : RayWeightPreserving w (T t) := rayBlockDiagonal_preservesDegree
        (fun i => (M i (k i t)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))
      (∀ a u v : I → ℕ, rayEvaluatedBlockMatrix M a (u+v) =
        rayEvaluatedBlockMatrix M a u * rayEvaluatedBlockMatrix M (a+u) v) →
      (∀ P : MvPolynomial I K, P ≠ 0 →
        ∀ᶠ t : ℕ in atTop, eval₂ embed (rayBlockOrbitPoint q α (fun i => k i t)) P ≠ 0) →
      let raw (t : ℕ) (ij : S × S) := T t ij.1 ij.2
      (∀ H ⊆ U, RayPiecewiseSyndetic H → orbitRelationIdeal ev raw H = orbitRelationIdeal ev raw U) →
      ∀ φ : (I → ℂ) → ℂ,
        let coeff := rayOrbitAnalyticCoefficients q s α φ
        (∀ t ∈ W, t₀ ≤ t →
          let e (i : I) := k i t - k i t₀
          let ψ : Matrix S S (Germ (𝓝 ξ) ℂ) := fun i j => Germ.ofFun (fun z => Ψ z i j)
          ∀ P ∈ orbitRelationIdeal ev raw U,
            eval₂Hom (coeff.comp (rayAdvanceRegular q e α))
              (fun ij => (ψ * (rayRegularBlockMatrix M e).map coeff) ij.1 ij.2) P = 0) →
        ∀ [Nonempty L] (τ : L → K) (gauge gi : Matrix L L F),
          gauge*gi = 1 → gi*gauge = 1 →
          let N (z : I → ℂ) := gauge.map (embed.comp ι) * rayMonomialMatrix w d (Ψ z) (weightΨ z)
          N ξ = rayMonomialMatrix w d (T t₀) (wt t₀) →
          dotProduct (embed ∘ τ) (rayAnalyticBlockMonomials x (rayBlockOrbitPoint q α 0) d) = 0 →
          let f (z : I → ℂ) :=
            rayAuxiliaryForm (embed ∘ τ) (N z) (rayAnalyticBlockMonomials x z d)
            ∀ (rows : ℕ → L × L → F) (D : ℕ → F),
              (∀ t ij, σ (rows t ij) = rayMonomialMatrix w d (T t) (wt t) ij.1 ij.2) →
              (∀ t, D t ≠ 0 ∧ IsIntegral ℤ (D t) ∧ (∀ i, IsIntegral ℤ (D t * rows t i))) →
              (∀ t T : ℕ, (∀ i, q i ^ k i t ≤ T) →
                ∀ σ' : F →ₐ[ℚ] ℂ, ‖σ' (D t)‖ ≤ B₀*(A₀^T)^e₀ ∧
                  ∀ i, ‖σ' (D t * rows t i)‖ ≤ B₀*(A₀^T)^e₀) →
              ∀ FF : MvPowerSeries I (MvPolynomial (L × L) F),
                (∀ a, (MvPowerSeries.coeff a FF).totalDegree ≤ 1) →
                MvPowerSeries.map (MvPolynomial.map ι) FF =
                  rayFormalAuxiliaryForm τ (fun j => ∏ s ∈ j.val.support,
                    (rayCoordinateSeries s.1 (rayAnalyticAugmentedSeries x s))^j.val s) →
                ∀ᶠ z in 𝓝 ξ, f z = 0 := by
  dsimp only
  intro size analyticΨ B r sums numeric law scalar stable φ transport inhabited τ gauge gi hgi hig normalization
    numerical rows D exactRows heights conjugates FF linear form
  let α : K := 1/(b:K)
  let s (i : I) := k i t₀
  let ξ := rayBlockOrbitPoint q α s
  let M i := rayRegularOrbitIterate q α i (B i)
  let w := rayBlockWeight (J := fun i => Option (J i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  letI : Nonempty L := inhabited
  let N (z : I → ℂ) := gauge.map (embed.comp ι) * rayMonomialMatrix w d (Ψ z) (weightΨ z)
  let f (z : I → ℂ) := rayAuxiliaryForm (embed ∘ τ) (N z) (rayAnalyticBlockMonomials x z d)
  have disc : InDisc α := reciprocalDisc hb
  have analyticN (i j : L) : AnalyticAt ℂ (fun z => N z i j) ξ :=
    rayMatrixProduct_analyticAmbient (fun _ => gauge.map (embed.comp ι))
      (fun z => rayMonomialMatrix w d (Ψ z) (weightΨ z)) ξ
      (fun _ _ => analyticAt_const)
      (fun i j => rayMonomialMatrix_analyticAmbient w d Ψ weightΨ ξ analyticΨ i j) i j
  have analyticF : AnalyticAt ℂ f ξ :=
    rayNormalizedForm_analytic x conv ξ (fun i => (size i).trans small) d τ N analyticN
  have centre : f ξ = 0 := by
    change rayAuxiliaryForm (embed ∘ τ) (N ξ) (rayAnalyticBlockMonomials x ξ d) = 0
    change N ξ = _ at normalization
    rw [normalization]
    have read := rayAnalyticBlockMatrix_atOrbit q hq α disc R A rhs B r sums numeric 0 s
    have zero := rayNormalizedForm_centreZero q hq x R A conv (fun i j => rhsConverges (rhs i j))
      eqs α disc s d τ numerical
    have matrix :
        rayMonomialMatrix w d (rayAnalyticBlockMatrix q R A (rayBlockOrbitPoint q α 0) s)
          (rayAnalyticBlockMatrix_weight q R A (rayBlockOrbitPoint q α 0) s) =
        rayMonomialMatrix w d (rayEvaluatedBlockTrajectory M s)
          (rayBlockDiagonal_preservesDegree
            (fun i => (M i (s i)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))) := by congr
    rw [matrix] at zero
    exact zero
  apply rayFixedOrbitLine ξ ρ size f analyticF N analyticN
  intro line radius C anchor rad c1 lineBound lineAnalytic boundN localN localF
  have normalized : N (line 0) =
      rayMonomialMatrix w d (rayEvaluatedBlockTrajectory M s)
        (rayBlockDiagonal_preservesDegree
          (fun i => (M i (s i)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))) := by
    rw [anchor]
    exact normalization
  have centreLine : f (line 0) = 0 := by rw [anchor]; exact centre
  exact rayActualAnchorVanishing ι σ embedAgree b hb A₀ B₀ hA hB e₀
    q hq x R A conv rhs eqs k monotone E error t₀ hU hW sub line ρpos small rad lineBound lineAnalytic Ψ weightΨ d
    anchor B r sums numeric law scalar stable φ transport τ gauge gi hgi hig normalized C c1 boundN localN
    centreLine localF rows D exactRows heights conjugates FF linear form

end ArticleI.Manuscript
