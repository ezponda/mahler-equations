import RayActualRemainderBound
import RayActualAuxiliaryLower
import RayAuxiliaryDisk
import RayAuxiliaryExponentialComparison

/-! Estimates of the same analytic auxiliary at the centre of its
circle and at the algebraic points of the synchronized orbit. -/
namespace ArticleI.Manuscript

open MvPolynomial Filter Metric
open scoped BigOperators Topology

set_option autoImplicit false

theorem rayMvPolynomialSeries_circle {Y Z : Type} [Fintype Y] [Fintype Z]
    (G : MvPowerSeries Z (MvPolynomial Y K)) (D p : ℕ) {r : ℝ} (hr : 0 < r)
    (degree : ∀ a, (MvPowerSeries.coeff a G).totalDegree ≤ D)
    (zero : ∀ a, a.degree < p → MvPowerSeries.coeff a G = 0)
    (summable : ∀ u, Summable (fun a : Z →₀ ℕ =>
      ‖embed ((MvPowerSeries.coeff a G).coeff u)‖ * r^(∑ i, a i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U E Gval : ℂ → ℂ) (j : ℕ) {radius domain η M s : ℝ},
      0 < radius → radius < domain → 0 < η → 1 ≤ M → 0 ≤ s → s ≤ r →
      AnalyticOnNhd ℂ U (ball (0 : ℂ) domain) →
      AnalyticOnNhd ℂ E (ball (0 : ℂ) domain) →
      AnalyticOnNhd ℂ Gval (ball (0 : ℂ) domain) →
      (fun z => U z ^ j * E z) =ᶠ[𝓝 (0 : ℂ)] Gval →
      (∀ z ∈ sphere (0 : ℂ) radius, η ≤ ‖U z‖) →
      ∀ (Yval : ℂ → Y → ℂ) (Zval : ℂ → Z → ℂ),
        (∀ z ∈ sphere (0 : ℂ) radius, (∀ i, ‖Yval z i‖ ≤ M) ∧ (∀ i, ‖Zval z i‖ ≤ s) ∧
          HasSum (rayMvTerm (eval₂Hom embed (Yval z)) (Zval z) G) (Gval z)) →
        ‖E 0‖ ≤ (M^D * (s / r)^p) * C / η^j := by
  obtain ⟨C, hC, bound⟩ := rayMvPolynomialSeries_tail G D p hr degree zero summable
  refine ⟨C, hC, ?_⟩
  intro U E Gval j radius domain η M s size inside eta mat nonneg sr au ae ag eq low Yval Zval actual
  refine rayAuxiliaryDisk_removeFactor U E Gval j size inside eta au ae ag eq low ?_
  intro z hz
  obtain ⟨matrix, orbit, sum⟩ := actual z hz
  exact bound (Yval z) (Zval z) s M nonneg sr mat matrix orbit (Gval z) sum

/-- The box estimates at a fixed circle give the exponential upper
bound for the centre value of the evaluated remainder. -/
theorem rayMvPolynomialSeries_exponentialCircles {Y Z : Type} [Fintype Y] [Fintype Z]
    (G : MvPowerSeries Z (MvPolynomial Y K)) (D p : ℕ) {r : ℝ} (hr : 0 < r)
    (degree : ∀ a, (MvPowerSeries.coeff a G).totalDegree ≤ D)
    (zero : ∀ a, a.degree < p → MvPowerSeries.coeff a G = 0)
    (summable : ∀ u, Summable (fun a : Z →₀ ℕ =>
      ‖embed ((MvPowerSeries.coeff a G).coeff u)‖ * r^(∑ i, a i)))
    (f : ℕ → ℂ) (W : Set ℕ) (j : ℕ) {radius domain η c g : ℝ}
    (size : 0 < radius) (interior : radius < domain) (eta : 0 < η) (pos : 0 < c) (growth : 0 ≤ g)
    (discs : ∀ᶠ t : ℕ in atTop, t ∈ W →
      ∃ (U E Gval : ℂ → ℂ) (Yval : ℂ → Y → ℂ) (Zval : ℂ → Z → ℂ),
        E 0 = f t ∧
        AnalyticOnNhd ℂ U (ball (0 : ℂ) domain) ∧
        AnalyticOnNhd ℂ E (ball (0 : ℂ) domain) ∧
        AnalyticOnNhd ℂ Gval (ball (0 : ℂ) domain) ∧
        (fun z => U z ^ j * E z) =ᶠ[𝓝 (0 : ℂ)] Gval ∧
        ∀ z ∈ sphere (0 : ℂ) radius, η ≤ ‖U z‖ ∧
          (∀ i, ‖Yval z i‖ ≤ Real.exp (g * (t + 1))) ∧
          (∀ i, ‖Zval z i‖ ≤ Real.exp (-c * Real.exp t)) ∧
          HasSum (rayMvTerm (eval₂Hom embed (Yval z)) (Zval z) G) (Gval z)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℕ in atTop, t ∈ W →
      ‖f t‖ ≤ B * Real.exp ((g*D) * (t + 1) - c*p * Real.exp t) := by
  obtain ⟨C, hC, bound⟩ := rayMvPolynomialSeries_circle G D p hr degree zero summable
  refine ⟨C / (r^p * η^j), div_nonneg hC (by positivity), ?_⟩
  have limits : Tendsto (fun t : ℕ => Real.exp (-c * Real.exp t)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop pos)
    simpa only [Function.comp_def, neg_mul] using h
  filter_upwards [discs, (tendsto_order.1 limits).2 r hr] with t available small present
  obtain ⟨U, E, Gval, Yval, Zval, value, au, ae, ag, eq, data⟩ := available present
  have matrix : 1 ≤ Real.exp (g * ((t : ℝ)+1)) :=
    Real.one_le_exp_iff.2 (by positivity)
  have upper := bound U E Gval j size interior eta matrix (Real.exp_pos _).le small.le
    au ae ag eq (fun z hz => (data z hz).1) Yval Zval (fun z hz => (data z hz).2)
  rw [value] at upper
  refine upper.trans_eq ?_
  rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have x : (D : ℝ) * (g * ((t : ℝ)+1)) + p * (-c * Real.exp t) =
      (g*D)*((t : ℝ)+1) - c*p*Real.exp t := by ring
  rw [← x, Real.exp_add]
  ring

/-- Apply the exact reciprocal height estimate and the exponential
comparison to one and the same algebraic auxiliary evaluation. -/
theorem rayReciprocalAuxiliary_exclude {L Y Z : Type} [Field L] [NumberField L]
    (b : ℕ) (hb : 2 ≤ b) (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (e : ℕ)
    (cap gain : ℝ) (hc : 0 < cap) (hg : 0 < gain) :
    ∃ a : ℕ, 0 < a ∧
      ∀ (P : MvPolynomial Y (MvPolynomial Z L)) (c : L), c ≠ 0 →
      ∀ m H : ℕ, 0 < H → m ≤ H → P.totalDegree ≤ m →
      (∀ u, (P.coeff u).totalDegree ≤ H) → (∀ u v, IsIntegral ℤ (c * (P.coeff u).coeff v)) →
      ∀ (T : ℕ → ℕ) (x : ℕ → Y → L) (u : ℕ → Z → ℕ) (D : ℕ → L),
        (∀ t, (T t : ℝ) ≤ cap * Real.exp t) →
        (∀ t i, u t i ≤ T t) →
        (∀ t, D t ≠ 0 ∧ IsIntegral ℤ (D t) ∧ (∀ i, IsIntegral ℤ (D t * x t i)) ∧
          ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (D t)‖ ≤ B * (A^(T t))^e ∧
            ∀ i, ‖σ (D t * x t i)‖ ≤ B * (A^(T t))^e) →
        ∀ (σ : L →ₐ[ℚ] ℂ) (W : Set ℕ) (K₀ slope growth : ℝ), 0 ≤ K₀ →
          let value (t : ℕ) := eval₂ (eval (fun i => (((b^(u t i) : ℕ) : L))⁻¹)) (x t) P
          (∀ N : ℕ, ∃ t ≥ N, t ∈ W ∧ value t ≠ 0) →
          (∀ᶠ t : ℕ in atTop, t ∈ W →
            ‖σ (value t)‖ ≤ K₀ * Real.exp (growth * (t + 1) + slope - gain * (a*H : ℕ) * Real.exp t)) →
          False := by
  obtain ⟨rate, rateNonneg, lower⟩ := rayReciprocalAuxiliary_lower (L := L) (Y := Y) (Z := Z)
    b hb A B hA hB e
  obtain ⟨a, ap, faster⟩ := rayAuxiliary_chooseSlope (lower := rate*cap) hg
  refine ⟨a, ap, ?_⟩
  intro P c cn m H Hpos mh degree pointDegree coeff
  obtain ⟨C, hC, low⟩ := lower P c cn m H mh degree pointDegree coeff
  intro T x u D scale common heights σ W K₀ slope growth Knonneg
  dsimp only
  intro frequent top
  let value (t : ℕ) := eval₂ (eval (fun i => (((b^(u t i) : ℕ) : L))⁻¹)) (x t) P
  have lowerBound : ∀ᶠ t : ℕ in atTop, t ∈ W → σ (value t) ≠ 0 →
      1 / (C * Real.exp (rate * cap * H * Real.exp t)) ≤ ‖σ (value t)‖ := by
    refine Eventually.of_forall fun t _ nonzero => ?_
    obtain ⟨dn, integral, entries, conjugates⟩ := heights t
    have compare : rate * H * (T t : ℝ) ≤ rate * cap * H * Real.exp t := by
      calc
        _ ≤ (rate * H) * (cap * Real.exp t) :=
          mul_le_mul_of_nonneg_left (scale t) (mul_nonneg rateNonneg (Nat.cast_nonneg H))
        _ = _ := by ring
    apply (one_div_le_one_div_of_le (mul_pos hC (Real.exp_pos _))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr compare) hC.le)).trans
    exact low (T t) (x t) (u t) (D t) dn (common t) integral entries conjugates
      (fun hz => nonzero (by rw [show value t = _ from hz, map_zero])) σ
  have frequent' (N : ℕ) : ∃ t ≥ N, t ∈ W ∧ σ (value t) ≠ 0 := by
    obtain ⟨t, htN, ht, nz⟩ := frequent N
    exact ⟨t, htN, ht, (map_ne_zero σ).mpr nz⟩
  exact rayAuxiliary_exponentialContradiction (fun t => σ (value t)) hC Knonneg
    (faster H Hpos) frequent' lowerBound top

end ArticleI.Manuscript
