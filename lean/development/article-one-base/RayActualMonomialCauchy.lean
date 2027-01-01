import RayActualFormalMonomials
import RayCertifiedAnalyticGrowth
import RayAuxiliaryContraction

/-! One fixed analytic disc gives the exponential estimate for every
auxiliary degree and cutoff. -/
namespace ArticleI.Manuscript

open Filter Metric MvPolynomial
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000

private theorem rayAuxiliaryRemainder_degree {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J]
    (τ : J → K) (g : J → MvPowerSeries Z K) {d : ℕ} (p D : ℕ)
    (P : Fin (d+1) → MvPolynomial (J × J) (MvPolynomial Z K))
    (degree : ∀ j, (P j).totalDegree ≤ D) :
    let F := rayFormalAuxiliaryForm τ g
    let P' (j : Fin (d+1)) := rayAuxiliaryPolynomialSeries (P j)
    let G := (∑ j, P' j * F^(j : ℕ)) - (rayAuxiliaryTruncate p F P' : MvPowerSeries Z _)
    ∀ a, (MvPowerSeries.coeff a G).totalDegree ≤ D+d := by
  dsimp only
  intro a
  by_cases lower : a.degree < p
  · rw [rayAuxiliaryTruncate_remainder _ _ _ a lower]
    simp
  have uncut := (rayAuxiliaryTruncate_degree (a.degree+1) D
    (Nat.zero_lt_succ _) (rayFormalAuxiliaryForm τ g) (rayFormalAuxiliaryForm_degree τ g)
    (fun j => rayAuxiliaryPolynomialSeries (P j))
    (fun j => rayAuxiliaryPolynomialSeries_coeff_degree (P j) D (degree j))).2 a
  let E := ∑ j, rayAuxiliaryPolynomialSeries (P j) * (rayFormalAuxiliaryForm τ g)^(j : ℕ)
  change ((MvPowerSeries.truncTotal (a.degree+1) E).coeff a).totalDegree ≤ D+d at uncut
  rw [MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_self _)] at uncut
  change (MvPowerSeries.coeff a (E - (MvPowerSeries.truncTotal p E : MvPowerSeries Z _))).totalDegree ≤ D+d
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_zero _ (Nat.le_of_not_gt lower),
    sub_zero]
  exact uncut

theorem rayActualMonomialCauchy {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (x R : ∀ i, J i → Series)
    (A : ∀ i, Matrix (J i) (J i) K)
    (conv : ∀ i j, Converges (x i j)) (convR : ∀ i j, Converges (R i j))
    (eqs : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l))
    (k : I → ℕ → ℕ) (monotone : ∀ i, Monotone (k i)) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E) (t₀ : ℕ)
    (W : Set ℕ) (line : ℂ → I → ℂ) {ρ domain : ℝ}
    (ρpos : 0 < ρ) (small : ρ < 1) (domainPos : 0 < domain)
    (inside : ∀ z ∈ ball (0 : ℂ) domain, ∀ i, ‖line z i‖ ≤ ρ)
    (aline : ∀ i, AnalyticOnNhd ℂ (fun z => line z i) (ball (0 : ℂ) domain))
    (d : I → ℕ) :
    let S := Σ i, Option (J i)
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    ∀ (τ : L → K) (N : ℂ → Matrix L L ℂ) (C : ℝ), 1 ≤ C →
      (∀ z ∈ ball (0 : ℂ) domain, ∀ i j, ‖N z i j‖ ≤ C) →
      (∀ i j, AnalyticOnNhd ℂ (fun z => N z i j) (ball (0 : ℂ) domain)) →
      let U (z : ℂ) := rayAuxiliaryForm (embed ∘ τ) (N z) (rayAnalyticBlockMonomials x (line z) d)
      U 0 = 0 →
      AnalyticOnNhd ℂ U (ball (0 : ℂ) domain) →
      (¬ ∀ᶠ z in 𝓝 (0 : ℂ), U z = 0) →
      let e (t : ℕ) (i : I) := k i t - k i t₀
      let z (t : ℕ) (u : ℂ) := rayCoordinateAdvance q (e t) (line u)
      let Y (t : ℕ) (u : ℂ) := N u * rayMonomialMatrix w d (rayAnalyticBlockMatrix q R A (line u) (e t))
        (rayAnalyticBlockMatrix_weight q R A (line u) (e t))
      let g (j : L) := ∏ s ∈ j.val.support,
        (rayCoordinateSeries s.1 (rayAnalyticAugmentedSeries x s))^j.val s
      let F := rayFormalAuxiliaryForm τ g
      ∃ gain : ℝ, 0 < gain ∧
        ∀ (p D n : ℕ) (P : Fin (n+1) → MvPolynomial (L × L) (MvPolynomial I K))
          (j : Fin (n+1)), (∀ i, i < j → P i = 0) → (∀ i, (P i).totalDegree ≤ D) →
          let T := rayAuxiliaryTruncate p F (fun i => rayAuxiliaryPolynomialSeries (P i))
          (∀ᶠ t : ℕ in atTop, t ∈ W → ∀ᶠ u in 𝓝 (0 : ℂ),
            eval₂ (eval₂Hom embed (fun ij => Y t u ij.1 ij.2)) (z t u) T = 0) →
          ∃ C' growth : ℝ, 0 ≤ C' ∧ ∀ᶠ t : ℕ in atTop, t ∈ W →
            ‖eval₂ (eval₂Hom embed (fun ij => Y t 0 ij.1 ij.2)) (z t 0)
              (commAlgEquiv K (L × L) I (P j))‖ ≤
                C' * Real.exp (growth * (t + 1) - gain*p * Real.exp t) := by
  dsimp only
  intro τ N C hC boundN analyticN center analyticU nonzeroU
  let S := Σ i, Option (J i)
  let w := rayBlockWeight (J := fun i => Option (J i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  let e (t : ℕ) (i : I) := k i t - k i t₀
  let z (t : ℕ) (u : ℂ) := rayCoordinateAdvance q (e t) (line u)
  let M (t : ℕ) (u : ℂ) := rayAnalyticBlockMatrix q R A (line u) (e t)
  let wt (t : ℕ) (u : ℂ) : RayWeightPreserving w (M t u) :=
    rayAnalyticBlockMatrix_weight q R A (line u) (e t)
  let Y (t : ℕ) (u : ℂ) := N u * rayMonomialMatrix w d (M t u) (wt t u)
  let g (j : L) := ∏ s ∈ j.val.support, (rayCoordinateSeries s.1 (rayAnalyticAugmentedSeries x s))^j.val s
  obtain ⟨gain, positive, contract⟩ := rayShiftedOrbit_contract q hq k monotone E error t₀ ρ ρpos small
  obtain ⟨c, hc, blockBound⟩ := rayAnalyticBlock_growth q hq k E error R A convR small
  let deg := Finset.univ.sup (fun a : L => a.val.sum (fun _ n => n))
  have degBound (a : L) : a.val.sum (fun _ n => n) ≤ deg :=
    Finset.le_sup (f := fun a : L => a.val.sum (fun _ n => n)) (Finset.mem_univ a)
  obtain ⟨growth, growthNonneg, monomialBound⟩ := rayAnalyticNormalizedMonomial_growth w d deg degBound hC hc
  refine ⟨gain, positive, ?_⟩
  intro p D n P j least degree tail
  have coefficient := (rayCompanionAuxiliaryRemainder_coefficients p D τ
    (fun s : S => s.1) (rayAnalyticAugmentedSeries x) (rayAnalyticAugmentedSeries_converges x conv)
    (fun j : L => j.val) (r := 1/2) (by norm_num) (by norm_num) P degree)
  obtain ⟨B, hB, bound⟩ := rayActualAuxiliary_cauchy τ g p (D+n) P j least
    (r := 1/2) (by norm_num) W _ center domainPos positive growthNonneg analyticU nonzeroU
    (fun t u ij => Y t u ij.1 ij.2) z (fun t u => rayAnalyticBlockMonomials x (z t u) d)
    (rayAuxiliaryRemainder_degree τ g p D P degree) coefficient.1 coefficient.2 (by
      filter_upwards [tail, eventually_ge_atTop t₀] with t cutoff later ht
      have within (u : ℂ) (hu : u ∈ ball (0 : ℂ) domain) (i : I) : ‖line u i‖ < 1 :=
        (inside u hu i).trans_lt small
      have orbitWithin (u : ℂ) (hu : u ∈ ball (0 : ℂ) domain) (i : I) : ‖z t u i‖ < 1 := by
        change ‖line u i ^ (q i ^ e t i)‖ < 1
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (within u hu i)
          (pow_ne_zero _ (by have := hq i; omega))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cutoff ht⟩
      · intro u hu ij
        have Bbound := blockBound t (e t) (line u) (fun i => Nat.sub_le _ _) (inside u hu)
        exact monomialBound (M t u) (wt t u) (N u) t (boundN u hu) Bbound ij.1 ij.2
      · intro u hu i
        exact contract t later i (line u i) (inside u hu i)
      · intro ij u hu
        exact rayMatrixProduct_analyticAlong N (fun z => rayMonomialMatrix w d (M t z) (wt t z)) u
          (fun i j => analyticN i j u hu)
          (fun i j => rayMonomialMatrix_analyticAlong w d (M t) (wt t) u
            (rayAnalyticBlockMatrix_analyticAlong q hq R A convR line u (fun i => aline i u hu)
              (within u hu) (e t)) i j) ij.1 ij.2
      · intro i u hu
        exact (aline i u hu).pow _
      · intro u hu j
        exact rayActualFormalMonomials_sum x conv (z t u) (orbitWithin u hu) d j
      · intro u hu
        exact rayAnalyticMonomialAuxiliaryForm_conserved q hq x R A conv convR eqs
          (line u) (within u hu) (e t) d τ (N u))
  exact ⟨B, growth * (D+n), hB, by simpa only [Nat.cast_add] using bound⟩

end ArticleI.Manuscript
