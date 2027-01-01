import Core.Criterion193

/-!
# Proposition 4.1 with the printed hypotheses (Article II, `core:criterion`)

The setting (specialization.tex, Section 4.1). `E` is a number field with a prescribed embedding `σ` in `ℂ`,
`α ∈ E` with `0 < |σ α| < 1`, and `x = α^{q^k}`. For each large `k`, `Z k` is a tuple of `t k` power series over
`E`, with `t` polynomially bounded. The two printed conditions are

* (i) `II105.ContactInput t Z`: for all polynomials `p₁, p₂` with nonnegative coefficients there is a polynomial
  `p₃` such that, for every large `k` and every nonzero `Q ∈ E[x, Z]` with `deg_Z Q ≤ p₁(k)` and
  `log(2 + deg_x Q) ≤ p₂(k)`, the series `Q(x, Z(x))` has a finite order `w` with `log(2 + w) ≤ p₃(k)`;
* (ii) `II193.Bounds t Z`: there are a fixed series `C` with `C(0) = 1`, an integer `a ≥ 1` and `c > 0` such that,
  for every large `k`, for `C` and every product `C Z_i`, and for every `T`, the sum of the absolute values of the
  coefficients through the index `T` is at most `(T+2)^c` at each embedding, and `a^⌈c log(T+2)⌉` clears these
  coefficients.

`II193.prop41` asks in addition that the series `Z_i` converge on the whole unit disc. The article only derives
from (ii) that they converge on a common smaller disc, since `C` may vanish in the unit disc. Here:

* `common_disc`: the printed sentence, with the explicit radius `1/(2·3^⌈c⌉)`, at every embedding;
* `specialization_criterion`: Proposition 4.1 without any hypothesis on convergence.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local

open II105 Filter PowerSeries Finset

section Series

/-- The coefficients of `1/F` when `F(0) = 1` and `|F_n| ≤ M^n` for `n ≥ 1`. -/
theorem norm_coeff_inv_le {F : PowerSeries ℂ} (h1 : constantCoeff F = 1) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ n, 1 ≤ n → ‖coeff n F‖ ≤ M ^ n) (n : ℕ) : ‖coeff n F⁻¹‖ ≤ (2 * M) ^ n := by
  have hF : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel F (by rw [h1]; exact one_ne_zero)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have split : ∑ ij ∈ antidiagonal n, coeff ij.1 F * coeff ij.2 F⁻¹ =
        ∑ k ∈ range (n + 1), coeff k F * coeff (n - k) F⁻¹ :=
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j F⁻¹) n
    have e := congrArg (coeff n) hF
    rw [coeff_mul, split, Finset.sum_range_succ', coeff_zero_eq_constantCoeff_apply,
      h1, one_mul, Nat.sub_zero] at e
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h1]
    · rw [coeff_one, ite_eq_right hn.ne'] at e
      have e' : coeff n F⁻¹ = -∑ k ∈ range n, coeff (k + 1) F * coeff (n - (k + 1)) F⁻¹ :=
        eq_neg_of_add_eq_zero_right e
      rw [e', norm_neg]
      have step : ∀ k ∈ range n, ‖coeff (k + 1) F * coeff (n - (k + 1)) F⁻¹‖ ≤ M ^ n * 2 ^ (n - 1 - k) := by
        intro k hk
        have hk' := mem_range.mp hk
        rw [norm_mul]
        refine (mul_le_mul (h (k + 1) (by omega)) (ih (n - (k + 1)) (by omega)) (norm_nonneg _)
          (pow_nonneg hM _)).trans_eq ?_
        rw [mul_pow, mul_left_comm, ← pow_add, show k + 1 + (n - (k + 1)) = n by omega,
          show n - (k + 1) = n - 1 - k by omega, mul_comm]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum step).trans ?_)
      rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k => (2 : ℝ) ^ k) n, geom_sum_eq (by norm_num) n,
        mul_pow, mul_comm ((2 : ℝ) ^ n)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM _)
      have : (0 : ℝ) < 2 ^ n := by positivity
      rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one]
      linarith

/-- Absolute convergence at a point passes to products. -/
theorem summable_mul_point {A B : PowerSeries ℂ} {z : ℂ} (ha : Summable fun n => ‖coeff n A * z ^ n‖)
    (hb : Summable fun n => ‖coeff n B * z ^ n‖) : Summable fun n => ‖coeff n (A * B) * z ^ n‖ := by
  refine (summable_congr fun n => ?_).mpr (summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb)
  rw [coeff_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]
  ring

/-- A geometric bound for the coefficients gives absolute convergence. -/
theorem summable_of_geometric {A : PowerSeries ℂ} {K M : ℝ} (hM : 0 ≤ M)
    (h : ∀ n, ‖coeff n A‖ ≤ K * M ^ n) {z : ℂ} (hz : M * ‖z‖ < 1) :
    Summable fun n => ‖coeff n A * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (mul_nonneg hM (norm_nonneg z)) hz).mul_left K)
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (pow_nonneg (norm_nonneg _) _)

end Series

section Bounds
variable {E : Type} [Field E]

/-- The radius of the common disc for the exponent `c` of condition (ii). -/
def commonRadius (c : ℝ) : ℝ := 1 / (2 * 3 ^ ⌈c⌉₊)

theorem commonRadius_pos (c : ℝ) : 0 < commonRadius c := by
  unfold commonRadius
  positivity

theorem two_add_le (n : ℕ) : (n : ℝ) + 2 ≤ 2 * 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    rw [pow_succ]
    linarith

theorem two_add_le_pow (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) + 2 ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    rw [pow_succ]
    linarith

theorem coeff_le_of_trunc (σ : E →+* ℂ) (F : PowerSeries E) {c : ℝ}
    (h : ∀ T : ℕ, TruncNorm σ F T ≤ (T + 2 : ℝ) ^ c) (n : ℕ) :
    ‖σ (coeff n F)‖ ≤ (n + 2 : ℝ) ^ ⌈c⌉₊ := by
  have h1 : ‖σ (coeff n F)‖ ≤ (n + 2 : ℝ) ^ c :=
    (Finset.single_le_sum (f := fun i => ‖σ (coeff i F)‖) (fun i _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (h n)
  refine h1.trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.le_ceil c)

/-- If `C(0) = 1` and `C`, `C Z` satisfy the bound in (ii) at the embedding `σ`, then `C` and `Z` converge
absolutely for `|z| < 1/(2·3^⌈c⌉)`. -/
theorem converge_near_zero (σ : E →+* ℂ) {C Z : PowerSeries E} (hC : constantCoeff C = 1) {c : ℝ}
    (h1 : ∀ T : ℕ, TruncNorm σ C T ≤ (T + 2 : ℝ) ^ c)
    (h2 : ∀ T : ℕ, TruncNorm σ (C * Z) T ≤ (T + 2 : ℝ) ^ c) {z : ℂ} (hz : ‖z‖ < commonRadius c) :
    (Summable fun n => ‖σ (coeff n C) * z ^ n‖) ∧ Summable fun n => ‖σ (coeff n Z) * z ^ n‖ := by
  set d := ⌈c⌉₊
  set M : ℝ := 3 ^ d with hM
  have M1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hz' : 2 * M * ‖z‖ < 1 := by
    rw [commonRadius, lt_div_iff₀ (by positivity)] at hz
    linarith
  have hz1 : M * ‖z‖ < 1 := by
    have := mul_nonneg (zero_le_one.trans M1) (norm_nonneg z)
    nlinarith
  have rough (F : PowerSeries E) (hF : ∀ T : ℕ, TruncNorm σ F T ≤ (T + 2 : ℝ) ^ c) (n : ℕ) :
      ‖coeff n (PowerSeries.map σ F)‖ ≤ 2 ^ d * M ^ n := by
    rw [coeff_map]
    refine (coeff_le_of_trunc σ F hF n).trans ?_
    rw [hM, ← pow_mul, mul_comm d n, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (two_add_le n) d
  have sC := summable_of_geometric (zero_le_one.trans M1) (rough C h1) hz1
  have sP := summable_of_geometric (zero_le_one.trans M1) (rough (C * Z) h2) hz1
  have c0 : constantCoeff (PowerSeries.map σ C) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hC, map_one]
  have sI : Summable fun n => ‖coeff n (PowerSeries.map σ C)⁻¹ * z ^ n‖ := by
    refine summable_of_geometric (K := 1) (M := 2 * M) (by linarith) (fun n => ?_) hz'
    rw [one_mul]
    refine norm_coeff_inv_le c0 (zero_le_one.trans M1) (fun m hm => ?_) n
    rw [coeff_map]
    refine (coeff_le_of_trunc σ C h1 m).trans ?_
    rw [hM, ← pow_mul, mul_comm d m, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (two_add_le_pow m hm) d
  have eZ : PowerSeries.map σ Z = (PowerSeries.map σ C)⁻¹ * PowerSeries.map σ (C * Z) := by
    rw [map_mul, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [c0]; exact one_ne_zero), one_mul]
  have sZ := summable_mul_point sI sP
  rw [← eZ] at sZ
  simp only [coeff_map] at sC sZ
  exact ⟨sC, sZ⟩

end Bounds

section Criterion
variable {E : Type} [Field E] [NumberField E]

/-- **The sentence before Proposition 4.1.** Under (ii) all the series `Z_i` converge absolutely on a common
disc, at every embedding of `E` and for every large `k`. The disc does not depend on `k`, so it contains
`α^{q^k}` for all large `k`. -/
theorem common_disc {t : ℕ → ℕ} {Z : (k : ℕ) → Fin (t k) → PowerSeries E} (h : II193.Bounds t Z) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ (i : Fin (t k)) (τ : E →+* ℂ) (z : ℂ), ‖z‖ < r →
      Summable fun n : ℕ => ‖τ (coeff n (Z k i)) * z ^ n‖ := by
  obtain ⟨C, hC, a, ha, c, hc, h⟩ := h
  refine ⟨commonRadius c, commonRadius_pos c, ?_⟩
  filter_upwards [h] with k hk i τ z hz
  exact (converge_near_zero τ hC (fun T => (hk C (Or.inl rfl) T).1 τ)
    (fun T => (hk _ (Or.inr ⟨i, rfl⟩) T).1 τ) hz).2

/-- The points `α^{q^k}` enter every disc about zero. -/
theorem eventually_small {q : ℕ} (hq : 2 ≤ q) {y : ℂ} (hy : ‖y‖ < 1) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, ‖y ^ q ^ k‖ < r := by
  have h1 : Tendsto (fun k : ℕ => q ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by omega)
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg y) hy).comp h1
  filter_upwards [h2.eventually (eventually_lt_nhds hr)] with k hk
  rw [norm_pow]
  exact hk

/-- **Article II, Proposition 4.1** (Specialization for a growing family; label `core:criterion`). Under the
printed assumptions there cannot be, for every sufficiently large `k`, a nonzero `W_k ∈ O_E[Z]` of fixed degree
`u ≥ 1` with `W_k(Z(α^{q^k})) = 0` and `log⁺ ‖W_k‖ ≤ exp(C₁ k)`.

The house bound is written as `|τ(coefficient)| ≤ exp(exp(C₁ k))` for every coefficient and every embedding `τ`.
The value `Z_i(α^{q^k})` is the sum of the series `sumValue σ (σ α ^ q^k) (Z k i)`; for large `k` it converges
absolutely, by `common_disc` and `eventually_small`, so no value is assigned by convention.

No external input: of the vendored OpenAI library only the abbreviation `MvPolynomial.coeff` occurs, and no theorem.
Difference: none. -/
theorem specialization_criterion (σ : E →+* ℂ) (α : E) (hα0 : 0 < ‖σ α‖) (hα1 : ‖σ α‖ < 1)
    {q : ℕ} (hq : 2 ≤ q) (t : ℕ → ℕ) (Z : (k : ℕ) → Fin (t k) → PowerSeries E)
    -- `t` is polynomially bounded in `k`
    (size : ∃ p : Polynomial ℝ, ∀ᶠ k in atTop, (t k : ℝ) ≤ p.eval (k : ℝ))
    -- conditions (i) and (ii)
    (contact : ContactInput t Z) (bounds : II193.Bounds t Z)
    (u : ℕ) (hu : 1 ≤ u) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ¬ ∀ᶠ k in atTop, ∃ W : MvPolynomial (Fin (t k)) (NumberField.RingOfIntegers E),
      W ≠ 0 ∧ W.totalDegree = u ∧
      (∀ m, ∀ τ : E →+* ℂ, ‖τ (algebraMap _ E (W.coeff m))‖ ≤ Real.exp (Real.exp (C₁ * k))) ∧
      MvPolynomial.eval₂ (σ.comp (algebraMap (NumberField.RingOfIntegers E) E))
        (fun i => sumValue σ (σ α ^ q ^ k) (Z k i)) W = 0 := by
  intro hw
  obtain ⟨F, hf, a, ha', c, hc, ts⟩ := bounds
  let e : ℝ := Module.finrank ℚ E
  let κ := -Real.log ‖σ α‖
  let ρ := κ / 2 / e
  have he : 1 ≤ e := by
    unfold e
    exact_mod_cast (show 1 ≤ Module.finrank ℚ E from Module.finrank_pos)
  have ep : 0 < e := by linarith
  have kp : 0 < κ := neg_pos.mpr (Real.log_neg hα0 hα1)
  have hr : 0 < ρ := by unfold ρ; positivity
  have hδ : e * ρ < κ := by
    unfold ρ
    rw [mul_div_cancel₀ _ ep.ne']
    linarith
  let v := fun k i => sumValue σ (σ α ^ q ^ k) (Z k i)
  obtain ⟨p, hp, aux⟩ := II117.short q E α σ t v hq hα0 hα1 size u C₁ ρ hu hC₁ hr hδ hw
  obtain ⟨H, hH⟩ := contact p p hp hp
  have margins := II113.enough p H he hc.le ha' hq (sub_pos.mpr hδ)
  obtain ⟨k, ⟨⟨⟨⟨w, s⟩, o⟩, m⟩, small⟩⟩ := ((((aux.and ts).and hH).and margins).and
    (eventually_small hq hα1 (commonRadius_pos c))).exists
  obtain ⟨W, Q, d, hW, div, nz, hd, dg, dx, sh, sz⟩ := w
  have ct := o Q nz (fun r h => by
    simpa [II112.wt, Finsupp.sum] using
      (show (II112.wt r : ℝ) ≤ d by exact_mod_cast dg r h).trans hd) dx
  have nh : 0 ≤ H.eval (k : ℝ) := by
    obtain ⟨i, _, hi⟩ := ct
    exact (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])).trans hi
  have eq : ‖σ α ^ q ^ k‖ = Real.exp (-κ * (q ^ k : ℕ)) := by
    unfold κ
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hα0, norm_pow]
  have cF : ∀ T : ℕ, TruncNorm σ F T ≤ (T + 2 : ℝ) ^ c := fun T => (s F (Or.inl rfl) T).1 σ
  have h0 : ∀ T : ℕ, TruncNorm σ (F * 0) T ≤ (T + 2 : ℝ) ^ c := fun T => by
    simp only [TruncNorm, mul_zero, map_zero, norm_zero, Finset.sum_const_zero]
    positivity
  refine II112.exclude F (Z k) σ α (q ^ k) d Q W a c ρ κ _ _ hf ha' hc.le hr.le
    ((Nat.cast_nonneg d).trans hd)
    (fun i => (converge_near_zero σ hf cF (fun T => (s _ (Or.inr ⟨i, rfl⟩) T).1 σ) small).2.of_norm)
    (converge_near_zero σ hf cF h0 small).1.of_norm
    ?_ hW div dg sh sz ct eq (m d hd nh)
  intro Y hy T
  obtain ⟨b, i⟩ := s Y hy T
  exact ⟨b, fun n hn => by rw [Nat.cast_pow]; exact i n hn⟩

end Criterion

end CandidateII.Local
