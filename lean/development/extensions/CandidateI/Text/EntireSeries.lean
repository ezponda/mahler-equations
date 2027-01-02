import CandidateI.Weights.ParameterDerivatives
import ArticleOne.I4BaseBound
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Article I, Section 16: the sentences before Corollary 16.11

For `Θ(z) = z` or `z/(1-z)` and `E_Θ(x) = ∑_{u ∈ ℕ^S} Θ(α^{s(u)}) x^u`: "With `z` in place of `α`, the series converges locally uniformly for `|z| < 1` and `x ∈ ℂ^S`, since
`s(u) ≥ 2^{∑_p u_p}`. Thus `E_Θ` is entire and we may differentiate term by term in `x`."

* `converges_locally_uniformly`: the first sentence.
* `entire`: `E_Θ` is holomorphic on `ℂ^S`.

The termwise differentiation is `CandidateI.Weights.entire_16_11`. As there, `seedCoeff S z Θ u` is `z^{s(u)}` for `Θ = false` and `z^{s(u)}/(1 - z^{s(u)})` for `Θ = true`.
-/

set_option autoImplicit false

open ArticleI CandidateI.Weights Filter Topology
open scoped Classical

namespace CandidateI.Text.EntireSeries
noncomputable section

variable {S : Alphabet}

/-- `|Θ(z^{s(u)})|` increases with `|z|`. -/
theorem seedCoeff_mono (hS : PrimeSet S) {z : ℂ} {r : ℝ} (le : ‖z‖ ≤ r) (r1 : r < 1) (Θ : Bool) (u : S →₀ ℕ) :
    ‖seedCoeff S z Θ u‖ ≤ ‖seedCoeff S (r : ℂ) Θ u‖ := by
  have r0 : 0 ≤ r := (norm_nonneg z).trans le
  have nr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg r0]
  have pw : ‖z‖ ^ index S u ≤ r ^ index S u := pow_le_pow_left₀ (norm_nonneg z) le _
  cases Θ with
  | false =>
    change ‖z ^ index S u‖ ≤ ‖(r : ℂ) ^ index S u‖
    rwa [norm_pow, norm_pow, nr]
  | true =>
    change ‖z ^ index S u / (1 - z ^ index S u)‖ ≤ ‖(r : ℂ) ^ index S u / (1 - (r : ℂ) ^ index S u)‖
    have q1 : r ^ index S u < 1 := pow_lt_one₀ r0 r1 (indexPos hS u).ne'
    have den : ‖1 - (r : ℂ) ^ index S u‖ = 1 - r ^ index S u := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have low : 1 - r ^ index S u ≤ ‖1 - z ^ index S u‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (z ^ index S u)
      rw [norm_one, norm_pow] at h
      linarith
    rw [norm_div, norm_div, norm_pow, norm_pow, nr, den]
    exact div_le_div₀ (pow_nonneg r0 _) pw (by linarith) low

theorem monomial_le {x : S → ℂ} {R : ℕ} (le : ‖x‖ ≤ R) (u : S →₀ ℕ) : ‖∏ p, x p ^ u p‖ ≤ (R : ℝ) ^ ∑ p, u p := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x p).trans le) _

/-- **Before Corollary 16.11**: "With `z` in place of `α`, the series converges locally uniformly for `|z| < 1` and `x ∈ ℂ^S`, since `s(u) ≥ 2^{∑_p u_p}`." The partial sums run over the
finite sets of indices `u`. Uses: none. -/
theorem converges_locally_uniformly (hS : PrimeSet S) (Θ : Bool) :
    (∀ u : S →₀ ℕ, 2 ^ ∑ p, u p ≤ index S u) ∧
    TendstoLocallyUniformlyOn (fun (F : Finset (S →₀ ℕ)) (q : ℂ × (S → ℂ)) => ∑ u ∈ F, seedCoeff S q.1 Θ u * ∏ p, q.2 p ^ u p)
      (fun q => ∑' u : S →₀ ℕ, seedCoeff S q.1 Θ u * ∏ p, q.2 p ^ u p) atTop {q | ‖q.1‖ < 1} := by
  refine ⟨fun u => I4Base.Reduction.sizeBound hS u, tendstoLocallyUniformlyOn_of_forall_exists_nhds fun q hq => ?_⟩
  obtain ⟨r, h1, h2⟩ := exists_between (show ‖q.1‖ < 1 from hq)
  obtain ⟨R, hR⟩ := exists_nat_gt ‖q.2‖
  have r0 : 0 ≤ r := (norm_nonneg _).trans h1.le
  have nr : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg r0]
  have opn : IsOpen {y : ℂ × (S → ℂ) | ‖y.1‖ < r ∧ ‖y.2‖ < R} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (opn.mem_nhds ⟨h1, hR⟩), tendstoUniformlyOn_tsum (seedCoeff_rapid hS nr Θ R) fun u y hy => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (seedCoeff_mono hS hy.1.le h2 Θ u) (monomial_le hy.2.le u) (norm_nonneg _) (norm_nonneg _)

/-- **Before Corollary 16.11**: "Thus `E_Θ` is entire." For `|t| < 1` the function `E_Θ(x) = ∑_u Θ(t^{s(u)}) x^u` is holomorphic on `ℂ^S`. Uses: none. -/
theorem entire (hS : PrimeSet S) {t : ℂ} (ht : ‖t‖ < 1) (Θ : Bool) :
    Differentiable ℂ fun x : S → ℂ => ∑' u : S →₀ ℕ, seedCoeff S t Θ u * ∏ p, x p ^ u p := by
  intro x
  obtain ⟨R, hR⟩ := exists_nat_gt (max 1 ‖x‖)
  have R1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans hR.le
  have R0 : (0 : ℝ) ≤ R := zero_le_one.trans R1
  let D : (S →₀ ℕ) → (S → ℂ) → ((S → ℂ) →L[ℂ] ℂ) := fun u y =>
    seedCoeff S t Θ u • ∑ p, (∏ q ∈ Finset.univ.erase p, y q ^ u q) • (((u p : ℂ) * y p ^ (u p - 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : S => ℂ) p)
  have der (u : S →₀ ℕ) (y : S → ℂ) : HasFDerivAt (fun x : S → ℂ => seedCoeff S t Θ u * ∏ p, x p ^ u p) (D u y) y := by
    have pr (p : S) : HasFDerivAt (fun x : S → ℂ => x p ^ u p)
        (((u p : ℂ) * y p ^ (u p - 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : S => ℂ) p) y :=
      (hasDerivAt_pow (u p) (y p)).comp_hasFDerivAt y (hasFDerivAt_apply p y)
    exact (HasFDerivAt.finsetProd fun p _ => pr p).const_mul (seedCoeff S t Θ u)
  have bd (u : S →₀ ℕ) (y : S → ℂ) (hy : y ∈ Metric.ball (0 : S → ℂ) R) :
      ‖D u y‖ ≤ ‖seedCoeff S t Θ u‖ * ((2 * R : ℕ) : ℝ) ^ (∑ p, u p) * Fintype.card S := by
    have yp (p : S) : ‖y p‖ ≤ R := (norm_le_pi_norm y p).trans (mem_ball_zero_iff.mp hy).le
    rw [norm_smul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul', ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p _ => ?_
    have one : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : S => ℂ) p‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_le_pi_norm v p
    have factor : ‖((u p : ℂ) * y p ^ (u p - 1))‖ ≤ ((2 * R : ℕ) : ℝ) ^ u p := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, Nat.cast_mul, mul_pow]
      refine mul_le_mul ?_ ((pow_le_pow_left₀ (norm_nonneg _) (yp p) _).trans (pow_le_pow_right₀ R1 (Nat.sub_le _ _))) (by positivity) (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n := u p)).le
    have others : ‖∏ q ∈ Finset.univ.erase p, y q ^ u q‖ ≤ ∏ q ∈ Finset.univ.erase p, ((2 * R : ℕ) : ℝ) ^ u q := by
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => ?_
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((yp q).trans ?_) _
      rw [Nat.cast_mul]
      exact le_mul_of_one_le_left R0 (by norm_num)
    rw [norm_smul, norm_smul, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p)]
    refine mul_le_mul others ?_ (by positivity) (by positivity)
    exact (mul_le_mul factor one (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have sum := (seedCoeff_rapid hS ht Θ (2 * R)).mul_right (Fintype.card S : ℝ)
  have at0 : Summable fun u : S →₀ ℕ => seedCoeff S t Θ u * ∏ p, (0 : S → ℂ) p ^ u p := ((entire_16_11 hS ht Θ).1 0).of_norm
  have R00 : (0 : ℝ) < R := zero_lt_one.trans_le R1
  exact (hasFDerivAt_tsum_of_isPreconnected sum Metric.isOpen_ball (convex_ball (0 : S → ℂ) (R : ℝ)).isPreconnected (fun u y _ => der u y) bd
    (Metric.mem_ball_self R00) at0 (mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt hR))).differentiableAt

end
end CandidateI.Text.EntireSeries
