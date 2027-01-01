import CandidateI.Weights.ParameterSymbols
import CandidateI.PrincipalFamily
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Corollaries 16.11 and 16.12: termwise differentiation in the parameters

For `c : ℕ^S → Ω` with `∑_u |c(u)| R^{|u|} < ∞` for every `R` (`Rapid c`), the series `∑_u c(u) x^u` may be
differentiated term by term in `x ∈ Ω^S`, in any complete normed field `Ω`.

* `derivSeries c j x = ∑_u c(u) ∏_p u_p (u_p - 1) ⋯ (u_p - j_p + 1) x_p^{u_p - j_p}`, with `0^0 = 1`.
* `derivSeries_tendsto`: the difference quotients in the variable `x_p` of the series of order `j` tend to
  the series of order `j + e_p`, at every point.
* `mixed_eq`: over `ℂ`, any succession of partial derivatives of `∑_u c(u) x^u` is the series
  `derivSeries c j`, where `j_p` counts the derivatives in `x_p`. The order does not matter.
* `rapid_power`, `rapid_lambert`: the coefficients `z^{s(u)}` and `z^{s(u)} / (1 - z^{s(u)})` with `|z| < 1` satisfy
  the condition, `s(u) = ∏_p p^{u_p}`.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset ArticleI ArticleI.Manuscript Filter Topology

variable {S : Alphabet}

section Normed
variable {Ω : Type} [NormedField Ω]

/-- `∑_u |c(u)| R^{|u|} < ∞` for every `R`. -/
def Rapid (c : (S →₀ ℕ) → Ω) : Prop :=
  ∀ R : ℕ, Summable fun u : S →₀ ℕ => ‖c u‖ * (R : ℝ) ^ ∑ p, u p

/-- The series `∑_u c(u) x^u` differentiated term by term, `j_p` times in `x_p`. -/
def derivSeries (c : (S →₀ ℕ) → Ω) (j : S → ℕ) (x : S → Ω) : Ω :=
  ∑' u : S →₀ ℕ, c u * ∏ p, dcoef (x p) (j p) (u p)

theorem descFactorial_bound (n j : ℕ) : (n.descFactorial j : ℝ) ≤ (j.factorial : ℝ) * 2 ^ n := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.choose_le_two_pow n j

theorem norm_cast_descFactorial (n j : ℕ) :
    ‖(n.descFactorial j : Ω)‖ ≤ (j.factorial : ℝ) * 2 ^ n := by
  refine le_trans ?_ (descFactorial_bound n j)
  have h := Nat.norm_cast_le (α := Ω) (n.descFactorial j)
  rwa [norm_one, mul_one] at h

theorem dcoef_bound {x : Ω} {R : ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (j n : ℕ) :
    ‖dcoef x j n‖ ≤ (j.factorial : ℝ) * (2 * R) ^ n := by
  unfold dcoef
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  refine mul_le_mul (norm_cast_descFactorial n j) ?_ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (pow_le_pow_right₀ hR (Nat.sub_le _ _))

theorem pow_diff_bound {t s : Ω} {R : ℝ} (hR : 1 ≤ R) (ht : ‖t‖ ≤ R) (hs : ‖s‖ ≤ R) (m : ℕ) :
    ‖t ^ m - s ^ m - (t - s) * (m * s ^ (m - 1))‖ ≤ (m : ℝ) ^ 2 * R ^ m * ‖t - s‖ ^ 2 := by
  have R0 : 0 ≤ R := zero_le_one.trans hR
  induction m with
  | zero => simp
  | succ m ih =>
    have e : t ^ (m + 1) - s ^ (m + 1) - (t - s) * (((m + 1 : ℕ) : Ω) * s ^ (m + 1 - 1)) =
        t * (t ^ m - s ^ m - (t - s) * (m * s ^ (m - 1))) + (t - s) ^ 2 * (m * s ^ (m - 1)) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
        push_cast
        ring
    rw [e]
    have h1 : ‖t * (t ^ m - s ^ m - (t - s) * (m * s ^ (m - 1)))‖ ≤
        R * ((m : ℝ) ^ 2 * R ^ m * ‖t - s‖ ^ 2) := by
      rw [norm_mul]
      exact mul_le_mul ht ih (norm_nonneg _) R0
    have h2 : ‖(t - s) ^ 2 * (m * s ^ (m - 1))‖ ≤ ‖t - s‖ ^ 2 * (m * R ^ (m + 1)) := by
      rw [norm_mul, norm_pow, norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hm : ‖(m : Ω)‖ ≤ m := by
        have h := Nat.norm_cast_le (α := Ω) m
        rwa [norm_one, mul_one] at h
      refine mul_le_mul hm ?_ (by positivity) (Nat.cast_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) hs _).trans (pow_le_pow_right₀ hR (by omega))
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 : 0 ≤ R ^ (m + 1) * ‖t - s‖ ^ 2 := by positivity
    have h4 : R * ((m : ℝ) ^ 2 * R ^ m * ‖t - s‖ ^ 2) + ‖t - s‖ ^ 2 * (m * R ^ (m + 1)) =
        ((m : ℝ) ^ 2 + m) * (R ^ (m + 1) * ‖t - s‖ ^ 2) := by ring
    rw [h4, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h3
    push_cast
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem dcoef_diff_bound {t s : Ω} {R : ℝ} (hR : 1 ≤ R) (ht : ‖t‖ ≤ R) (hs : ‖s‖ ≤ R) (j n : ℕ) :
    ‖dcoef t j n - dcoef s j n - (t - s) * dcoef s (j + 1) n‖ ≤
      (j.factorial : ℝ) * (8 * R) ^ n * ‖t - s‖ ^ 2 := by
  have R0 : 0 ≤ R := zero_le_one.trans hR
  have e : dcoef t j n - dcoef s j n - (t - s) * dcoef s (j + 1) n =
      (n.descFactorial j : Ω) *
        (t ^ (n - j) - s ^ (n - j) - (t - s) * ((n - j : ℕ) * s ^ (n - j - 1))) := by
    unfold dcoef
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring
  rw [e, norm_mul]
  have h1 : ((n - j : ℕ) : ℝ) ^ 2 ≤ 4 ^ n := by
    have h : (n - j) ^ 2 ≤ 4 ^ n := by
      have h0 : n - j ≤ 2 ^ n := (Nat.sub_le _ _).trans Nat.lt_two_pow_self.le
      calc (n - j) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left h0 2
        _ = 4 ^ n := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    exact_mod_cast h
  have h2 : R ^ (n - j) ≤ R ^ n := pow_le_pow_right₀ hR (Nat.sub_le _ _)
  have h3 : ((n - j : ℕ) : ℝ) ^ 2 * R ^ (n - j) * ‖t - s‖ ^ 2 ≤ 4 ^ n * R ^ n * ‖t - s‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
  refine (mul_le_mul (norm_cast_descFactorial n j) ((pow_diff_bound hR ht hs (n - j)).trans h3)
    (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
  ring

/-- The product of the factorials `j_p!`. -/
def facts (j : S → ℕ) : ℝ := ∏ p, ((j p).factorial : ℝ)

theorem facts_nonneg (j : S → ℕ) : 0 ≤ facts j :=
  Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

theorem prod_dcoef_bound {x : S → Ω} {R : ℝ} (hR : 1 ≤ R) (hx : ∀ p, ‖x p‖ ≤ R) (j : S → ℕ)
    (u : S →₀ ℕ) : ‖∏ p, dcoef (x p) (j p) (u p)‖ ≤ facts j * (2 * R) ^ ∑ p, u p := by
  rw [norm_prod, facts, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => dcoef_bound hR (hx p) _ _

theorem prod_diff_bound {x : S → Ω} {R : ℝ} (hR : 1 ≤ R) (hx : ∀ p, ‖x p‖ ≤ R) (j : S → ℕ)
    (p : S) {t : Ω} (ht : ‖t‖ ≤ R) (u : S →₀ ℕ) :
    ‖∏ q, dcoef (Function.update x p t q) (j q) (u q) - ∏ q, dcoef (x q) (j q) (u q) -
      (t - x p) * ∏ q, dcoef (x q) (Function.update j p (j p + 1) q) (u q)‖ ≤
      facts j * (8 * R) ^ (∑ q, u q) * ‖t - x p‖ ^ 2 := by
  classical
  have R0 : 0 ≤ R := zero_le_one.trans hR
  have s1 : ∏ q, dcoef (Function.update x p t q) (j q) (u q) =
      dcoef t (j p) (u p) * ∏ q ∈ univ.erase p, dcoef (x q) (j q) (u q) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ p), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (mem_erase.1 hq).1]
  have s2 : ∏ q, dcoef (x q) (j q) (u q) =
      dcoef (x p) (j p) (u p) * ∏ q ∈ univ.erase p, dcoef (x q) (j q) (u q) :=
    (Finset.mul_prod_erase _ _ (mem_univ p)).symm
  have s3 : ∏ q, dcoef (x q) (Function.update j p (j p + 1) q) (u q) =
      dcoef (x p) (j p + 1) (u p) * ∏ q ∈ univ.erase p, dcoef (x q) (j q) (u q) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ p), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (mem_erase.1 hq).1]
  have e : ∏ q, dcoef (Function.update x p t q) (j q) (u q) - ∏ q, dcoef (x q) (j q) (u q) -
      (t - x p) * ∏ q, dcoef (x q) (Function.update j p (j p + 1) q) (u q) =
      (dcoef t (j p) (u p) - dcoef (x p) (j p) (u p) - (t - x p) * dcoef (x p) (j p + 1) (u p)) *
        ∏ q ∈ univ.erase p, dcoef (x q) (j q) (u q) := by
    rw [s1, s2, s3]
    ring
  rw [e, norm_mul]
  have h1 := dcoef_diff_bound hR ht (hx p) (j p) (u p)
  have h2 : ‖∏ q ∈ univ.erase p, dcoef (x q) (j q) (u q)‖ ≤
      ∏ q ∈ univ.erase p, ((j q).factorial : ℝ) * (8 * R) ^ u q := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun q _ => ?_
    refine (dcoef_bound hR (hx q) _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [facts, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase univ (fun q => ((j q).factorial : ℝ) * (8 * R) ^ u q) (mem_univ p)]
  ring

theorem derivSeries_summable {c : (S →₀ ℕ) → Ω} (hc : Rapid c) (j : S → ℕ) (x : S → Ω) :
    Summable fun u : S →₀ ℕ => ‖c u * ∏ p, dcoef (x p) (j p) (u p)‖ := by
  obtain ⟨R, hR⟩ := exists_nat_ge (1 + ∑ p, ‖x p‖)
  have pos : 0 ≤ ∑ p, ‖x p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have R1 : (1 : ℝ) ≤ R := by linarith
  have hx (p : S) : ‖x p‖ ≤ R := by
    have : ‖x p‖ ≤ ∑ p, ‖x p‖ :=
      Finset.single_le_sum (f := fun p => ‖x p‖) (fun _ _ => norm_nonneg _) (mem_univ p)
    linarith
  have s := (hc (2 * R)).mul_left (facts j)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_) s
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (prod_dcoef_bound R1 hx j u) (norm_nonneg _)).trans
    (le_of_eq ?_)
  push_cast
  ring

variable [CompleteSpace Ω]

/-- **Termwise differentiation.** The partial derivative in `x_p` of the series of order `j` is the
series of order `j + e_p`, as a limit of difference quotients. -/
theorem derivSeries_tendsto {c : (S →₀ ℕ) → Ω} (hc : Rapid c) (j : S → ℕ) (p : S) (x : S → Ω) :
    Tendsto (fun t => (derivSeries c j (Function.update x p t) - derivSeries c j x) / (t - x p))
      (𝓝[≠] x p) (𝓝 (derivSeries c (Function.update j p (j p + 1)) x)) := by
  obtain ⟨R, hR⟩ := exists_nat_ge (1 + ∑ p, ‖x p‖)
  have pos : 0 ≤ ∑ p, ‖x p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have R1 : (1 : ℝ) ≤ R := by linarith
  have hx1 (q : S) : ‖x q‖ + 1 ≤ R := by
    have : ‖x q‖ ≤ ∑ p, ‖x p‖ :=
      Finset.single_le_sum (f := fun p => ‖x p‖) (fun _ _ => norm_nonneg _) (mem_univ q)
    linarith
  have hx (q : S) : ‖x q‖ ≤ R := (le_add_of_nonneg_right zero_le_one).trans (hx1 q)
  let B : ℝ := ∑' u : S →₀ ℕ, facts j * (‖c u‖ * ((8 * R : ℕ) : ℝ) ^ ∑ q, u q)
  have sB := (hc (8 * R)).mul_left (facts j)
  -- the second order bound
  have bound (t : Ω) (ht : ‖t‖ ≤ R) :
      ‖derivSeries c j (Function.update x p t) - derivSeries c j x -
        (t - x p) * derivSeries c (Function.update j p (j p + 1)) x‖ ≤ B * ‖t - x p‖ ^ 2 := by
    have a1 := (derivSeries_summable hc j (Function.update x p t)).of_norm
    have a2 := (derivSeries_summable hc j x).of_norm
    have a3 := (derivSeries_summable hc (Function.update j p (j p + 1)) x).of_norm
    unfold derivSeries
    rw [← a1.tsum_sub a2, ← a3.tsum_mul_left (t - x p), ← (a1.sub a2).tsum_sub (a3.mul_left _)]
    refine tsum_of_norm_bounded (sB.hasSum.mul_right (‖t - x p‖ ^ 2)) fun u => ?_
    have e : c u * ∏ q, dcoef (Function.update x p t q) (j q) (u q) -
        c u * ∏ q, dcoef (x q) (j q) (u q) -
        (t - x p) * (c u * ∏ q, dcoef (x q) (Function.update j p (j p + 1) q) (u q)) =
        c u * (∏ q, dcoef (Function.update x p t q) (j q) (u q) - ∏ q, dcoef (x q) (j q) (u q) -
          (t - x p) * ∏ q, dcoef (x q) (Function.update j p (j p + 1) q) (u q)) := by ring
    rw [e, norm_mul]
    refine (mul_le_mul_of_nonneg_left (prod_diff_bound R1 hx j p ht u) (norm_nonneg _)).trans
      (le_of_eq ?_)
    push_cast
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun t : Ω => B * ‖t - x p‖) (𝓝[≠] x p) (𝓝 0) := by
    have h : Tendsto (fun t : Ω => B * ‖t - x p‖) (𝓝 (x p)) (𝓝 (B * ‖x p - x p‖)) :=
      (Continuous.mul continuous_const (continuous_id.sub continuous_const).norm).tendsto _
    rw [sub_self, norm_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  have near : ∀ᶠ t in 𝓝[≠] x p, t ∈ Metric.ball (x p) 1 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [near, self_mem_nhdsWithin] with t ht ne
  have ne' : t - x p ≠ 0 := sub_ne_zero.2 ne
  have ht' : ‖t‖ ≤ R := by
    rw [Metric.mem_ball, dist_eq_norm] at ht
    have : ‖t‖ ≤ ‖t - x p‖ + ‖x p‖ := by simpa using norm_add_le (t - x p) (x p)
    linarith [hx1 p]
  have e : (derivSeries c j (Function.update x p t) - derivSeries c j x) / (t - x p) -
      derivSeries c (Function.update j p (j p + 1)) x =
      (derivSeries c j (Function.update x p t) - derivSeries c j x -
        (t - x p) * derivSeries c (Function.update j p (j p + 1)) x) / (t - x p) := by
    rw [sub_div (_ - _), mul_div_cancel_left₀ _ ne']
  rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 ne')]
  refine (bound t ht').trans (le_of_eq ?_)
  ring

end Normed

/-! ### Mixed partial derivatives over `ℂ` -/

/-- The partial derivative `∂/∂x_p` of a function on `ℂ^S`. -/
def partialDeriv (p : S) (f : (S → ℂ) → ℂ) : (S → ℂ) → ℂ :=
  fun x => deriv (fun t => f (Function.update x p t)) (x p)

theorem hasDerivAt_derivSeries {c : (S →₀ ℕ) → ℂ} (hc : Rapid c) (j : S → ℕ) (p : S) (x : S → ℂ) :
    HasDerivAt (fun t => derivSeries c j (Function.update x p t))
      (derivSeries c (Function.update j p (j p + 1)) x) (x p) := by
  refine hasDerivAt_iff_tendsto_slope.2 ((derivSeries_tendsto hc j p x).congr fun t => ?_)
  rw [slope_def_field, Function.update_eq_self]

theorem partialDeriv_derivSeries {c : (S →₀ ℕ) → ℂ} (hc : Rapid c) (j : S → ℕ) (p : S) :
    partialDeriv p (derivSeries c j) = derivSeries c (Function.update j p (j p + 1)) :=
  funext fun x => (hasDerivAt_derivSeries hc j p x).deriv

/-- Any succession `l` of partial derivatives of `∑_u c(u) x^u` is the series differentiated term by term,
`j_p` being the number of derivatives in `x_p` in the list `l`. -/
theorem mixed_eq {c : (S →₀ ℕ) → ℂ} (hc : Rapid c) (l : List S) :
    l.foldr partialDeriv (fun x => ∑' u : S →₀ ℕ, c u * ∏ p, x p ^ u p) =
      derivSeries c fun p => l.count p := by
  induction l with
  | nil =>
    funext x
    simp [derivSeries, dcoef]
  | cons p l ih =>
    rw [List.foldr_cons, ih, partialDeriv_derivSeries hc]
    congr 1
    funext q
    by_cases h : q = p
    · subst h
      rw [Function.update_self, List.count_cons_self]
    · rw [Function.update_of_ne h]
      simp [Ne.symm h]

/-- Every multi-index `j` is the count of some succession of partial derivatives. -/
theorem exists_word (j : S → ℕ) : ∃ l : List S, ∀ p, l.count p = j p := by
  have key : ∀ T : Finset S, ∃ l : List S, ∀ p, l.count p = if p ∈ T then j p else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert q T hq ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨List.replicate (j q) q ++ l, fun p => ?_⟩
      rw [List.count_append, hl]
      by_cases h : p = q
      · subst h
        rw [List.count_replicate_self]
        simp [hq]
      · rw [List.count_replicate]
        simp [h, Ne.symm h]
  obtain ⟨l, hl⟩ := key univ
  exact ⟨l, fun p => (hl p).trans (ite_eq_left (mem_univ p))⟩

/-! ### The two families of coefficients -/

section Coefficients
variable {Ω : Type} [NormedField Ω]

theorem rapid_power (hS : PrimeSet S) {z : Ω} (hz : ‖z‖ < 1) :
    Rapid fun u : S →₀ ℕ => z ^ index S u := by
  intro R
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn hz
  have r0 : (0 : ℝ) ≤ r := (norm_nonneg z).trans h1.le
  have en : ‖embed (r : K)‖ = r := by
    rw [map_ratCast, Complex.norm_ratCast, abs_of_nonneg r0]
  have s := PrincipalFamily.symbolSum hS embed (symb_regular (S := S) (fun _ => (R : K)) 0)
    (α := (r : K)) (by rw [en]; exact_mod_cast h2)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun u => ?_) s
  have co : MvPowerSeries.coeff u (symb (S := S) (fun _ => (R : K)) 0) = (R : K) ^ ∑ p, u p := by
    rw [coeff_symb, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [dcoef]
  have n1 : ‖embed (MvPowerSeries.coeff u (symb (S := S) (fun _ => (R : K)) 0)) *
      embed (r : K) ^ index S u‖ = (R : ℝ) ^ (∑ p, u p) * (r : ℝ) ^ index S u := by
    rw [co, norm_mul, norm_pow (embed (r : K)), en, map_pow, norm_pow, map_natCast,
      Complex.norm_natCast]
  rw [n1, norm_pow, mul_comm (‖z‖ ^ index S u)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1.le _) (by positivity)

theorem one_sub_bound (hS : PrimeSet S) {z : Ω} (hz : ‖z‖ < 1) (u : S →₀ ℕ) :
    1 - ‖z‖ ≤ ‖1 - z ^ index S u‖ := by
  have h1 : ‖z ^ index S u‖ ≤ ‖z‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) hz.le (indexPos hS u).ne'
  have h2 := norm_sub_norm_le (1 : Ω) (z ^ index S u)
  rw [norm_one] at h2
  linarith

theorem rapid_lambert (hS : PrimeSet S) {z : Ω} (hz : ‖z‖ < 1) :
    Rapid fun u : S →₀ ℕ => z ^ index S u / (1 - z ^ index S u) := by
  intro R
  have pos : 0 < 1 - ‖z‖ := by linarith
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun u => ?_)
    ((rapid_power hS hz R).mul_left (1 - ‖z‖)⁻¹)
  rw [norm_div, ← mul_assoc, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
  exact inv_anti₀ pos (one_sub_bound hS hz u)

end Coefficients

end
end CandidateI.Weights
