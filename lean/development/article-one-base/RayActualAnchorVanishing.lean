import RayActualAuxiliaryContradiction
import RayActualCutoffTransport
import RayActualAnchorEvaluation

/-! Discharge the exact centre and cutoff assumptions of the
auxiliary comparison using the certified companion trajectory. -/
namespace ArticleI.Manuscript

open Filter Metric MvPolynomial
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem rayActualAnchorVanishing {I F : Type} [Fintype I] [DecidableEq I] [Nonempty I]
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
    (line : ℂ → I → ℂ) {ρ domain : ℝ}
    (ρpos : 0 < ρ) (small : ρ < 1) (domainPos : 0 < domain)
    (inside : ∀ z ∈ ball (0 : ℂ) domain, ∀ i, ‖line z i‖ ≤ ρ)
    (aline : ∀ i, AnalyticOnNhd ℂ (fun z => line z i) (ball (0 : ℂ) domain))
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
    line 0 = ξ →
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
          let N (z : ℂ) := gauge.map (embed.comp ι) * rayMonomialMatrix w d (Ψ (line z)) (weightΨ (line z))
          N 0 = rayMonomialMatrix w d (T t₀) (wt t₀) →
          ∀ C : ℝ, 1 ≤ C →
            (∀ z ∈ ball (0 : ℂ) domain, ∀ i j, ‖N z i j‖ ≤ C) →
            (∀ i j, AnalyticOnNhd ℂ (fun z => N z i j) (ball (0 : ℂ) domain)) →
            let f (z : ℂ) := rayAuxiliaryForm (embed ∘ τ) (N z) (rayAnalyticBlockMonomials x (line z) d)
            f 0 = 0 →
            AnalyticOnNhd ℂ f (ball (0 : ℂ) domain) →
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
                ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
  dsimp only
  intro line0 B r sums numeric law scalar stable φ transport inhabited τ gauge gi hgi hig normalization
    C hC boundN analyticN centre analytic rows D exactRows heights conjugates FF linear form
  by_contra nonzero
  let α : K := 1/(b:K)
  let s (i : I) := k i t₀
  let ξ := rayBlockOrbitPoint q α s
  let M i := rayRegularOrbitIterate q α i (B i)
  let Kdepth (t : ℕ) (i : I) := k i t
  let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (Kdepth t)
  let S := Σ i, Option (J i)
  let w := rayBlockWeight (J := fun i => Option (J i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  letI : Nonempty L := inhabited
  let T (t : ℕ) := rayEvaluatedBlockTrajectory M (Kdepth t)
  let wt (t : ℕ) : RayWeightPreserving w (T t) := rayBlockDiagonal_preservesDegree
    (fun i => (M i (k i t)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))
  let value (t : ℕ) (ij : L × L) := rayMonomialMatrix w d (T t) (wt t) ij.1 ij.2
  let N (z : ℂ) := gauge.map (embed.comp ι) * rayMonomialMatrix w d (Ψ (line z)) (weightΨ (line z))
  have read : (fun t (ij : L × L) => σ (rows t ij)) = value := funext fun t => funext (exactRows t)
  have disc : InDisc α := reciprocalDisc hb
  have separates (P : MvPolynomial I K) (pn : P ≠ 0) :
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0 := by
    obtain ⟨t, ht⟩ := (scalar P pn).exists
    exact ⟨Kdepth t, ht⟩
  change line 0 = ξ at line0
  have centreMap : Tendsto line (𝓝 (0 : ℂ)) (𝓝 ξ) := by
    rw [← line0]
    exact continuousAt_pi.mpr fun i => (aline i 0 (mem_ball_self domainPos)).continuousAt
  have stableMono (H : Set ℕ) (subH : H ⊆ U) (large : RayPiecewiseSyndetic H) :
      orbitRelationIdeal ev value H = orbitRelationIdeal ev value U := by
    obtain ⟨pull, _, eq⟩ := rayMonomialOrbitIdeal_pullback (A := RayOrbitRing q α) w d
    change orbitRelationIdeal ev value H = _
    rw [show orbitRelationIdeal ev value H = _ from eq ev T wt H,
      show orbitRelationIdeal ev value U = _ from eq ev T wt U, stable H subH large]
  refine rayActualAuxiliaryContradiction ι σ embedAgree b hb A₀ B₀ hA hB e₀
    q hq x R A conv (fun i j => rhsConverges (rhs i j)) eqs
    k monotone E error t₀ hU hW sub line ρpos small domainPos inside aline d τ N C hC boundN analyticN
    centre analytic nonzero rows D heights conjugates scalar (by rw [read]; exact stableMono) ?_ gauge gi hgi hig FF linear form ?_
  · filter_upwards [eventually_ge_atTop t₀] with t later _
    have block := rayAnalyticBlockMatrix_atOrbit q hq α disc R A rhs B r sums numeric s (Kdepth t-s)
    have analytical : rayAnalyticBlockMatrix q R A (line 0) (Kdepth t-s) =
        rayEvaluatedBlockMatrix M s (Kdepth t-s) := by rw [line0]; exact block
    obtain ⟨point, matrix⟩ := rayActualNormalizedCentre q α R A M law (line 0) Kdepth monotone t₀ t later
      line0 analytical d
    constructor
    · change rayCoordinateAdvance q (Kdepth t-Kdepth t₀) (line 0) = _
      rw [point]
      funext i
      change embed ((1/(b:K))^(q i ^ k i t)) = _
      rw [one_div, map_pow, map_inv₀, map_natCast]
    · intro ij
      change (N 0 * rayMonomialMatrix w d (rayAnalyticBlockMatrix q R A (line 0) (Kdepth t-s)) _) ij.1 ij.2 = _
      change N 0 = rayMonomialMatrix w d (T t₀) (wt t₀) at normalization
      rw [normalization]
      exact (congrFun (congrFun matrix ij.1) ij.2).trans (exactRows t ij).symm
  · rw [read]
    intro P hP
    filter_upwards [eventually_ge_atTop t₀] with t later ht
    let e := Kdepth t-s
    have analyticRead := rayOrbitAnalyticCoefficients_block q hq α disc separates R A rhs B r
      sums numeric s e φ
    exact centreMap.eventually <|
      rayCertifiedActualCutoff q α Kdepth t₀ t R A M φ Ψ weightΨ d hU stable scalar
        (transport t ht later) analyticRead (gauge.map ι) P hP

end ArticleI.Manuscript
