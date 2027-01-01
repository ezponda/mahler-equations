import RayActualMonomialCauchy
import RayActualSaturatedIdeal
import RayAuxiliaryFixedFieldContradiction
import RayAuxiliaryCenterEvaluation

/-! Apply the Cauchy estimate and the arithmetic lower bound to the
same first coefficient. The Taylor cutoff must vanish for the actual
analytic trajectory and its centre must be the arithmetic trajectory. -/
namespace ArticleI.Manuscript

open Filter Metric MvPolynomial
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem rayActualAuxiliaryContradiction {I F : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Field F] [NumberField F]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (ι : F →+* K) (σ : F →ₐ[ℚ] ℂ) (embedAgree : σ.toRingHom = embed.comp ι)
    (b : ℕ) (hb : 2 ≤ b) (A₀ B₀ : ℝ) (hA : 1 ≤ A₀) (hB : 1 ≤ B₀) (e₀ : ℕ)
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (x R : ∀ i, J i → Series)
    (A : ∀ i, Matrix (J i) (J i) K)
    (conv : ∀ i j, Converges (x i j)) (convR : ∀ i j, Converges (R i j))
    (eqs : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l))
    (k : I → ℕ → ℕ) (monotone : ∀ i, Monotone (k i)) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E) (t₀ : ℕ)
    {U W : Set ℕ} (hU : RayPiecewiseSyndetic U) (hW : RayPiecewiseSyndetic W) (sub : W ⊆ U)
    (line : ℂ → I → ℂ) {ρ domain : ℝ}
    (ρpos : 0 < ρ) (small : ρ < 1) (domainPos : 0 < domain)
    (inside : ∀ z ∈ ball (0 : ℂ) domain, ∀ i, ‖line z i‖ ≤ ρ)
    (aline : ∀ i, AnalyticOnNhd ℂ (fun z => line z i) (ball (0 : ℂ) domain))
    (d : I → ℕ) :
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    ∀ [Nonempty L] (τ : L → K) (N : ℂ → Matrix L L ℂ) (C : ℝ), 1 ≤ C →
      (∀ z ∈ ball (0 : ℂ) domain, ∀ i j, ‖N z i j‖ ≤ C) →
      (∀ i j, AnalyticOnNhd ℂ (fun z => N z i j) (ball (0 : ℂ) domain)) →
      let f (z : ℂ) := rayAuxiliaryForm (embed ∘ τ) (N z) (rayAnalyticBlockMonomials x (line z) d)
      f 0 = 0 →
      AnalyticOnNhd ℂ f (ball (0 : ℂ) domain) →
      (¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0) →
      let e (t : ℕ) (i : I) := k i t - k i t₀
      let z (t : ℕ) (u : ℂ) := rayCoordinateAdvance q (e t) (line u)
      let Y (t : ℕ) (u : ℂ) := N u * rayMonomialMatrix w d (rayAnalyticBlockMatrix q R A (line u) (e t))
        (rayAnalyticBlockMatrix_weight q R A (line u) (e t))
      let g (j : L) := ∏ s ∈ j.val.support,
        (rayCoordinateSeries s.1 (rayAnalyticAugmentedSeries x s))^j.val s
      let F₀ := rayFormalAuxiliaryForm τ g
      let α : K := 1/(b:K)
      let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (fun i => k i t)
      ∀ (rows : ℕ → L × L → F) (D : ℕ → F),
        (∀ t, D t ≠ 0 ∧ IsIntegral ℤ (D t) ∧ (∀ i, IsIntegral ℤ (D t * rows t i))) →
        (∀ t T : ℕ, (∀ i, q i ^ k i t ≤ T) →
          ∀ σ' : F →ₐ[ℚ] ℂ, ‖σ' (D t)‖ ≤ B₀*(A₀^T)^e₀ ∧
            ∀ i, ‖σ' (D t * rows t i)‖ ≤ B₀*(A₀^T)^e₀) →
        let value (t : ℕ) (ij : L × L) := σ (rows t ij)
        let I₀ := rayAuxiliarySaturatedIdeal q α (orbitRelationIdeal ev value U)
        (∀ P : MvPolynomial I K, P ≠ 0 →
          ∀ᶠ t : ℕ in atTop, eval₂ embed (rayBlockOrbitPoint q α (fun i => k i t)) P ≠ 0) →
        (∀ T ⊆ U, RayPiecewiseSyndetic T → orbitRelationIdeal ev value T = orbitRelationIdeal ev value U) →
        (∀ᶠ t : ℕ in atTop, t ∈ W →
          z t 0 = (fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t)) ∧ ∀ ij : L × L, Y t 0 ij.1 ij.2 = value t ij) →
        ∀ (gauge gi : Matrix L L F), gauge*gi = 1 → gi*gauge = 1 →
          ∀ FF : MvPowerSeries I (MvPolynomial (L × L) F),
            (∀ a, (MvPowerSeries.coeff a FF).totalDegree ≤ 1) →
            MvPowerSeries.map (MvPolynomial.map ι) FF = F₀ →
            (∀ P : MvPolynomial (L × L) (MvPolynomial I K),
              rayAuxiliaryQuotientMap (rayAuxiliaryGaugeIdeal (gauge.map ι) I₀) P = 0 →
              ∀ᶠ t : ℕ in atTop, t ∈ W → ∀ᶠ u in 𝓝 (0 : ℂ),
                eval₂Hom (eval₂Hom embed (z t u)) (fun ij => Y t u ij.1 ij.2) P = 0) →
            False := by
  dsimp only
  intro inhabited τ N C hC boundN analyticN center analytic nonzero rows D heights conjugates
    eventualNonzero stable centreAgreement gauge gi hgi hig FF linear form cutoff
  let w := rayBlockWeight (J := fun i => Option (J i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  letI : Nonempty L := inhabited
  let α : K := 1/(b:K)
  let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (fun i => k i t)
  let value (t : ℕ) (ij : L × L) := σ (rows t ij)
  let I₀ := rayAuxiliarySaturatedIdeal q α (orbitRelationIdeal ev value U)
  obtain ⟨gain, positive, estimate⟩ := rayActualMonomialCauchy q hq x R A conv convR eqs k monotone E error
    t₀ W line ρpos small domainPos inside aline d τ N C hC boundN analyticN center analytic nonzero
  have proper : (1 : MvPolynomial (L × L) (RayAuxiliaryField K I)) ∉ I₀ :=
    rayAuxiliarySaturatedOrbit_proper q α (fun t i => k i t) value hU eventualNonzero
  apply rayAuxiliaryFixedField_contradiction ι σ embedAgree b hb A₀ B₀ hA hB e₀ q hq k E error
    gain positive rows D heights conjugates hW sub I₀ proper gauge gi hgi hig FF linear stable
    (fun P hP => hP)
  intro a n H P j least cut
  let P' (i : Fin (n+1)) := MvPolynomial.map (MvPolynomial.map ι) (P i).val
  have dBound (i : Fin (n+1)) :
      (P' i).totalDegree ≤ Fintype.card (L × L)*n := by
    refine le_trans ?_ ((mem_rayAuxiliaryBidegreeSpace _).1 (P i).property).1
    rw [totalDegree, Finset.sup_le_iff]
    intro u hu
    exact le_totalDegree (support_map_subset _ _ hu)
  have least' (i : Fin (n+1)) (h : i < j) : P' i = 0 := by simp [P', least i h]
  rw [form] at cut
  have physical := cutoff _ cut
  obtain ⟨B, growth, hB, upper⟩ := estimate (a*H) (Fintype.card (L × L)*n) n P' j least' dBound (by
    filter_upwards [physical] with t point ht
    filter_upwards [point ht] with u hu
    exact (rayAuxiliaryFlip_eval₂ embed _ _ _).symm.trans hu)
  refine ⟨B, growth, 0, hB, ?_⟩
  filter_upwards [upper, centreAgreement] with t bnd read ht
  have exactValue := bnd ht
  dsimp only [P'] at exactValue
  rw [rayAuxiliaryMixed_eval₂_map, ← embedAgree] at exactValue
  obtain ⟨zEq, vEq⟩ := read ht
  rw [zEq, funext vEq] at exactValue
  simpa only [add_zero] using exactValue

end ArticleI.Manuscript
