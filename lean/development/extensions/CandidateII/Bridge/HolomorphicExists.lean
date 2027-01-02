import CandidateII.Bridge.ParameterTaylor

/-!
# The holomorphic solution of (1.2) exists and is unique (Article II, Section 1.1)

The article: "Hence the solution is jointly holomorphic in `z` and the parameters".

* `exists_holomorphicSolution`: one function `Φ(z, v, w)`, holomorphic for `|z| < 1` and all complex `v, w`, is the solution around every node.
* `HolomorphicSolution.unique`: two jointly holomorphic solutions around the same node agree. `HolomorphicMain.lean` has the uniqueness for
  fixed `v, w` among the functions that are holomorphic in `z`.

Difference: the proof is not the printed one, which sums over the words in the substitutions. Here the coefficients of the solution, divided by
`ρ^{-k} k^s`, form a bounded sequence `x` with `x = y + T(v, w) x`, where `T(v, w)` is affine in `(v, w)` and, for
`s` large, `‖T(v₀, w₀)‖ < 1`. So `x = (1 - T(v, w))⁻¹ y` is holomorphic in `(v, w)` near `(v₀, w₀)`, and its value at `z` is holomorphic in the three
variables. The expansion over words and the printed bound for the words of length `k` are in `Words.lean`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Bridge

open Filter Topology PowerSeries II105 II106 II107 BoundedContinuousFunction

/-! ### Weighted bounded sequences of coefficients -/

section Weighted

/-- The weight of the coefficient of `z^k`. -/
def wt (ρ : ℝ) (s k : ℕ) : ℝ := ρ⁻¹ ^ k * (k : ℝ) ^ s

theorem wt_nonneg {ρ : ℝ} (h : 0 < ρ) (s k : ℕ) : 0 ≤ wt ρ s k := by unfold wt; positivity

theorem wt_pos {ρ : ℝ} (h : 0 < ρ) (s : ℕ) {k : ℕ} (hk : k ≠ 0) : 0 < wt ρ s k := by
  have : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  unfold wt; positivity

theorem wt_zero (ρ : ℝ) {s : ℕ} (hs : s ≠ 0) : wt ρ s 0 = 0 := by simp [wt, hs]

theorem wt_le {ρ : ℝ} (h : 0 < ρ) (h1 : ρ ≤ 1) (s : ℕ) {k n : ℕ} (hk : 2 * k ≤ n) : wt ρ s k ≤ (1 / 2) ^ s * wt ρ s n := by
  have i1 : ρ⁻¹ ^ k ≤ ρ⁻¹ ^ n := pow_le_pow_right₀ ((one_le_inv₀ h).mpr h1) (by omega)
  have i2 : (k : ℝ) ≤ 1 / 2 * n := by
    have : ((2 * k : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    push_cast at this
    linarith
  calc wt ρ s k ≤ ρ⁻¹ ^ n * (1 / 2 * n) ^ s := by unfold wt; gcongr
    _ = (1 / 2) ^ s * wt ρ s n := by unfold wt; rw [mul_pow]; ring

/-- The power series with the coefficients `wt k * x k`. -/
def ser (ρ : ℝ) (s : ℕ) : (ℕ →ᵇ ℂ) →ₗ[ℂ] PowerSeries ℂ where
  toFun x := PowerSeries.mk fun k => (wt ρ s k : ℂ) * x k
  map_add' x y := by ext k; simp [mul_add]
  map_smul' a x := by ext k; simp; ring

theorem coeff_ser (ρ : ℝ) (s : ℕ) (x : ℕ →ᵇ ℂ) (k : ℕ) : coeff k (ser ρ s x) = (wt ρ s k : ℂ) * x k := by simp [ser]

/-- `f(z^m)`, zero for `m = 0`. -/
def ex (m : ℕ) (f : PowerSeries ℂ) : PowerSeries ℂ := if h : m ≠ 0 then expand m h f else 0

theorem ex_add (m : ℕ) (f g : PowerSeries ℂ) : ex m (f + g) = ex m f + ex m g := by unfold ex; split <;> simp

theorem ex_smul (m : ℕ) (a : ℂ) (f : PowerSeries ℂ) : ex m (a • f) = a • ex m f := by unfold ex; split <;> simp

theorem coeff_ex_mul {m : ℕ} (hm : 2 ≤ m) (f : PowerSeries ℂ) (k : ℕ) : coeff (m * k) (ex m f) = coeff k f := by
  rw [ex, dite_eq_left (by omega : m ≠ 0)]; simp

theorem coeff_ex_of_not_dvd {m : ℕ} (hm : 2 ≤ m) (f : PowerSeries ℂ) {k : ℕ} (h : ¬ m ∣ k) : coeff k (ex m f) = 0 := by
  rw [ex, dite_eq_left (by omega : m ≠ 0)]; exact coeff_expand_of_not_dvd m (by omega) f h

/-- The sum of the absolute values of the coefficients. -/
def size (a : Polynomial ℂ) : ℝ := ∑ i ∈ a.support, ‖a.coeff i‖

theorem size_nonneg (a : Polynomial ℂ) : 0 ≤ size a := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem sum_range_le_size (a : Polynomial ℂ) (n : ℕ) : ∑ i ∈ Finset.range n, ‖a.coeff i‖ ≤ size a := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ a.support) fun i _ h =>
    Polynomial.mem_support_iff.mpr fun e => h (by rw [e, norm_zero])]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.mp hi).2) fun _ _ _ => norm_nonneg _

theorem norm_coeff_le {ρ : ℝ} (h : 0 < ρ) (h1 : ρ ≤ 1) (s : ℕ) {m : ℕ} (hm : 2 ≤ m) (a : Polynomial ℂ) (x : ℕ →ᵇ ℂ) (n : ℕ) :
    ‖coeff n (a.toPowerSeries * ex m (ser ρ s x))‖ ≤ size a * ((1 / 2) ^ s * wt ρ s n * ‖x‖) := by
  have one (j : ℕ) (hj : j ≤ n) : ‖coeff j (ex m (ser ρ s x))‖ ≤ (1 / 2) ^ s * wt ρ s n * ‖x‖ := by
    by_cases hd : m ∣ j
    · obtain ⟨k, rfl⟩ := hd
      rw [coeff_ex_mul hm, coeff_ser, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg h s k)]
      have : 2 * k ≤ n := (Nat.mul_le_mul_right k hm).trans hj
      exact mul_le_mul (wt_le h h1 s this) (x.norm_coe_le_norm k) (norm_nonneg _)
        (mul_nonneg (by positivity) (wt_nonneg h s n))
    · rw [coeff_ex_of_not_dvd hm _ hd, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (wt_nonneg h s n)) (norm_nonneg _)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), ‖a.coeff i‖ * ((1 / 2) ^ s * wt ρ s n * ‖x‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Polynomial.coeff_coe]
        exact mul_le_mul_of_nonneg_left (one _ (Nat.sub_le n i)) (norm_nonneg _)
    _ = (∑ i ∈ Finset.range (n + 1), ‖a.coeff i‖) * ((1 / 2) ^ s * wt ρ s n * ‖x‖) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_range_le_size a _)
        (mul_nonneg (mul_nonneg (by positivity) (wt_nonneg h s n)) (norm_nonneg _))

/-- The operator `f ↦ a(z) f(z^m)` on the weighted coefficients. -/
def op {ρ : ℝ} (h : 0 < ρ) (h1 : ρ ≤ 1) (s : ℕ) {m : ℕ} (hm : 2 ≤ m) (a : Polynomial ℂ) : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) := by
  have bound (x : ℕ →ᵇ ℂ) (n : ℕ) :
      ‖((wt ρ s n)⁻¹ : ℂ) * coeff n (a.toPowerSeries * ex m (ser ρ s x))‖ ≤ size a * (1 / 2) ^ s * ‖x‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg h s n)]
    have nn : 0 ≤ size a * (1 / 2) ^ s * ‖x‖ := mul_nonneg (mul_nonneg (size_nonneg a) (by positivity)) (norm_nonneg _)
    rcases (wt_nonneg h s n).eq_or_lt with e | e
    · rw [← e, inv_zero, zero_mul]; exact nn
    · rw [inv_mul_le_iff₀ e]
      refine (norm_coeff_le h h1 s hm a x n).trans (le_of_eq ?_)
      ring
  exact LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun n => ((wt ρ s n)⁻¹ : ℂ) * coeff n (a.toPowerSeries * ex m (ser ρ s x))) _ (bound x)
      map_add' := fun x y => by ext n; simp [ex_add, mul_add]
      map_smul' := fun b x => by ext n; simp [ex_smul]; ring }
    (size a * (1 / 2) ^ s)
    (fun x => (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg (size_nonneg a) (by positivity)) (norm_nonneg _))).mpr (bound x))

variable {ρ : ℝ} (h : 0 < ρ) (h1 : ρ ≤ 1) {s : ℕ}

theorem op_apply (s : ℕ) {m : ℕ} (hm : 2 ≤ m) (a : Polynomial ℂ) (x : ℕ →ᵇ ℂ) (n : ℕ) :
    op h h1 s hm a x n = ((wt ρ s n)⁻¹ : ℂ) * coeff n (a.toPowerSeries * ex m (ser ρ s x)) := rfl

theorem norm_op_le (s : ℕ) {m : ℕ} (hm : 2 ≤ m) (a : Polynomial ℂ) : ‖op h h1 s hm a‖ ≤ size a * (1 / 2) ^ s := by
  unfold op
  exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (size_nonneg a) (by positivity)) _

theorem op_add (s : ℕ) {m : ℕ} (hm : 2 ≤ m) (a b : Polynomial ℂ) : op h h1 s hm (a + b) = op h h1 s hm a + op h h1 s hm b := by
  ext x n; simp [op_apply, add_mul, mul_add]

theorem op_C_mul (s : ℕ) {m : ℕ} (hm : 2 ≤ m) (c : ℂ) (a : Polynomial ℂ) : op h h1 s hm (Polynomial.C c * a) = c • op h h1 s hm a := by
  ext x n; simp [op_apply, mul_assoc]; ring

theorem ser_op (hs : s ≠ 0) {m : ℕ} (hm : 2 ≤ m) (a : Polynomial ℂ) (x : ℕ →ᵇ ℂ) :
    ser ρ s (op h h1 s hm a x) = a.toPowerSeries * ex m (ser ρ s x) := by
  ext n
  rw [coeff_ser, op_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · have z : coeff 0 (ex m (ser ρ s x)) = 0 := by
      have := coeff_ex_mul hm (ser ρ s x) 0
      rw [mul_zero] at this
      rw [this, coeff_ser, wt_zero ρ hs]; simp
    rw [coeff_zero_eq_constantCoeff_apply] at z
    rw [wt_zero ρ hs, Complex.ofReal_zero, zero_mul, coeff_zero_eq_constantCoeff_apply, map_mul, z, mul_zero]
  · have : (wt ρ s n : ℂ) ≠ 0 := by exact_mod_cast (wt_pos h s hn).ne'
    rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]

/-- The value at `z` of the series `ser x`, as a functional of `x`. -/
def evalAt (ρ : ℝ) (s : ℕ) (z : ℂ) : (ℕ →ᵇ ℂ) →L[ℂ] ℂ := ∑' n : ℕ, z ^ n • ((wt ρ s n : ℂ) • BoundedContinuousFunction.evalCLM ℂ n)

include h in
theorem bound_evalAt (s n : ℕ) {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖z ^ n • ((wt ρ s n : ℂ) • BoundedContinuousFunction.evalCLM (β := ℂ) ℂ n)‖ ≤ (n : ℝ) ^ s * (r / ρ) ^ n := by
  have i : ‖BoundedContinuousFunction.evalCLM (β := ℂ) ℂ n‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact x.norm_coe_le_norm n
  rw [norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg h s n)]
  calc ‖z‖ ^ n * (wt ρ s n * ‖BoundedContinuousFunction.evalCLM (β := ℂ) ℂ n‖) ≤ r ^ n * (wt ρ s n * 1) := by
        have := wt_nonneg h s n
        gcongr
    _ = (n : ℝ) ^ s * (r / ρ) ^ n := by rw [wt, div_pow, inv_pow]; ring

include h in
theorem summable_bound (s : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < ρ) : Summable fun n : ℕ => (n : ℝ) ^ s * (r / ρ) ^ n := by
  apply summable_pow_mul_geometric_of_norm_lt_one
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_lt_one h).mpr hr'

include h in
theorem evalAt_apply (s : ℕ) {z : ℂ} (hz : ‖z‖ < ρ) (x : ℕ →ᵇ ℂ) : evalAt ρ s z x = fn (ser ρ s x) z := by
  have sm : Summable fun n : ℕ => z ^ n • ((wt ρ s n : ℂ) • BoundedContinuousFunction.evalCLM (β := ℂ) ℂ n) :=
    Summable.of_norm_bounded (summable_bound h s (norm_nonneg z) hz) fun n => bound_evalAt h s n (norm_nonneg z) le_rfl
  have e := (ContinuousLinearMap.apply ℂ ℂ x).map_tsum sm
  simp only [ContinuousLinearMap.apply_apply] at e
  rw [evalAt, e, fn]
  refine tsum_congr fun n => ?_
  simp [coeff_ser]; ring

include h in
theorem analytic_evalAt (s : ℕ) : AnalyticOnNhd ℂ (evalAt ρ s) (Metric.ball 0 ρ) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro z hz
  have hz' : ‖z‖ < ρ := by simpa using hz
  obtain ⟨r, r1, r2⟩ := exists_between hz'
  have r0 : 0 ≤ r := (norm_nonneg _).trans r1.le
  have key := Complex.differentiableOn_tsum_of_summable_norm (U := Metric.ball (0 : ℂ) r)
    (F := fun (n : ℕ) (z : ℂ) => z ^ n • ((wt ρ s n : ℂ) • BoundedContinuousFunction.evalCLM (β := ℂ) ℂ n))
    (summable_bound h s r0 r2)
    (fun n => ((differentiable_id.pow n).smul_const _).differentiableOn) Metric.isOpen_ball
    (fun n w hw => bound_evalAt h s n r0 (by simpa using (Metric.mem_ball.mp hw).le))
  exact (key.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using r1))).differentiableWithinAt

end Weighted

/-! ### The holomorphic solution exists -/

section Existence

theorem coeff_mul_ex_eq_zero {m : ℕ} (hm : 2 ≤ m) (a f : PowerSeries ℂ) {n : ℕ} (hf : ∀ k, k < n ∨ k = 0 → coeff k f = 0) :
    coeff n (a * ex m f) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases hd : m ∣ p.2
  · obtain ⟨k, hk⟩ := hd
    rw [hk, coeff_ex_mul hm, hf k, mul_zero]
    rcases Nat.eq_zero_or_pos k with h | h
    · exact Or.inr h
    · left
      have : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm
      omega
  · rw [coeff_ex_of_not_dvd hm _ hd, mul_zero]

/-- A formal solution is determined by the equation and `f(0) = 0`. -/
theorem formal_unique {ι : Type} (S : Finset ι) {m : ι → ℕ} (hm : ∀ d ∈ S, 2 ≤ m d) (a : ι → PowerSeries ℂ) (γ : PowerSeries ℂ)
    {f f' : PowerSeries ℂ} (h0 : coeff 0 f = 0) (h0' : coeff 0 f' = 0) (h : f = γ + ∑ d ∈ S, a d * ex (m d) f)
    (h' : f' = γ + ∑ d ∈ S, a d * ex (m d) f') : f = f' := by
  have sub (m : ℕ) : ex m (f - f') = ex m f - ex m f' := by unfold ex; split <;> simp
  have e : f - f' = ∑ d ∈ S, a d * ex (m d) (f - f') := by
    conv_lhs => rw [h, h']
    simp only [sub, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [← sub_eq_zero]
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [e, map_sum, map_zero]
    refine Finset.sum_eq_zero fun d hd => coeff_mul_ex_eq_zero (hm d hd) _ _ fun k hk => ?_
    rcases hk with hk | rfl
    · simpa using ih k hk
    · rw [map_sub, h0, h0', sub_zero]

variable {q l : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}

/-- The solution of (1.2) as a power series in `z`, at complex values of the parameters. -/
def solutionSeries (t : Data l q I G) (hq : 2 ≤ q) (c : I) (g : G c) (v w : ℂ) : PowerSeries ℂ :=
  hassePair 0 0 (II107.unique (K := ℂ) t c (v, w) g hq).choose

theorem solutionSeries_eq (t : Data l q I G) (hq : 2 ≤ q) (c : I) (g : G c) (v w : ℂ) :
    coeff 0 (solutionSeries t hq c g v w) = 0 ∧ solutionSeries t hq c g v w = input t ℂ c g +
      ∑ d ∈ alphabet t c, (weight t c (v, w) d).toPowerSeries * ex (q * d) (solutionSeries t hq c g v w) := by
  have sol := (II107.unique (K := ℂ) t c (v, w) g hq).choose_spec.1
  refine ⟨sol.1 0 0, ?_⟩
  have e := pairEq t c (v, w) g _ sol 0 0
  refine (show solutionSeries t hq c g v w = _ from e).trans ?_
  simp only [and_self, ite_true]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  have nz : q * d ≠ 0 := by
    have := letter t c hq d hd
    omega
  rw [pairBranch]
  simp only [lt_irrefl, and_false, II106.subst, ex, dite_eq_left nz, hasse_expandParameters, ite_false, add_zero]
  rfl

end Existence

section Existence

variable {q l : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}

/-- The input `p/(1-z^a)^b` as a weighted sequence. -/
theorem exists_input (t : Data l q I G) (c : I) (g : G c) {ρ : ℝ} (h : 0 < ρ) (h1 : ρ < 1) {s : ℕ} (hs : s ≠ 0) :
    ∃ y : ℕ →ᵇ ℂ, ser ρ s y = input t ℂ c g := by
  have sm := inputConv (K := ℂ) t c g (z := (ρ : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg h.le])
  have zero : coeff 0 (input t ℂ c g) = 0 := by
    have e : constantCoeff (liftP ℂ (t.p c g)).toPowerSeries = 0 := by
      have := ((t.ok c).2.2.2.2 g).2.1
      rw [← Polynomial.coeff_zero_eq_eval_zero] at this
      rw [Polynomial.constantCoeff_coe, liftP, Polynomial.coeff_map, this, map_zero]
    rw [input, coeff_zero_eq_constantCoeff_apply, map_mul, e, mul_zero]
  have bound (n : ℕ) : ‖((wt ρ s n)⁻¹ : ℂ) * coeff n (input t ℂ c g)‖ ≤ ∑' k, ‖term (ρ : ℂ) (input t ℂ c g) k‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [zero, mul_zero, norm_zero]
      exact tsum_nonneg fun _ => norm_nonneg _
    · refine le_trans ?_ (sm.le_tsum n fun _ _ => norm_nonneg _)
      have k1 : (1 : ℝ) ≤ (n : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)
      rw [term, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h.le,
        Real.norm_of_nonneg (wt_nonneg h s n), mul_comm, Algebra.algebraMap_self_apply]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [wt, mul_inv, inv_pow, inv_inv]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ k1)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete _ _ bound, ?_⟩
  ext n
  rw [coeff_ser]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [wt_zero ρ hs, zero]; simp
  · have : (wt ρ s n : ℂ) ≠ 0 := by exact_mod_cast (wt_pos h s hn).ne'
    simp [this]

/-- `(1 - T(x))⁻¹` is analytic where `‖T(x)‖ < 1`. -/
theorem analyticAt_resolvent {A E : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E → A} {x : E} (hT : AnalyticAt ℂ T x) (small : ‖T x‖ < 1) : AnalyticAt ℂ (fun y => Ring.inverse (1 - T y)) x := by
  have h1 : AnalyticAt ℂ Ring.inverse (1 - T x) := analyticAt_inverse (𝕜 := ℂ) (Units.oneSub (T x) small)
  exact AnalyticAt.comp (f := fun y => 1 - T y) h1 (analyticAt_const.sub hT)

theorem analyticAt_apply {P X : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {L : P → X →L[ℂ] ℂ} {x : P → X} {p : P} (hL : AnalyticAt ℂ L p) (hx : AnalyticAt ℂ x p) : AnalyticAt ℂ (fun p => L p (x p)) p :=
  AnalyticAt.comp (g := fun u : X × (X →L[ℂ] ℂ) => ContinuousLinearMap.apply ℂ ℂ u.1 u.2) (f := fun p => (x p, L p))
    ((ContinuousLinearMap.apply ℂ ℂ : X →L[ℂ] (X →L[ℂ] ℂ) →L[ℂ] ℂ).analyticAt_bilinear _) (hx.prod hL)

/-- The solution of (1.2) is holomorphic in the argument and the two parameters together. -/
theorem analytic_solution (t : Data l q I G) (hq : 2 ≤ q) (c : I) (g : G c) :
    AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × ℂ => fn (solutionSeries t hq c g p.1.2 p.2) p.1.1) {p | ‖p.1.1‖ < 1} := by
  rintro ⟨⟨z₀, v₀⟩, w₀⟩ hz
  obtain ⟨ρ, r1, r2⟩ := exists_between (show ‖z₀‖ < 1 from hz)
  have h : 0 < ρ := (norm_nonneg _).trans_lt r1
  let M : ℝ := ∑ d ∈ (alphabet t c).attach, size (weight t c (v₀, w₀) d.val)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => size_nonneg _
  obtain ⟨s', hs'⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (M + 1) by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  let s := s' + 1
  have hs : s ≠ 0 := Nat.succ_ne_zero _
  let T (v w : ℂ) : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) :=
    ∑ d ∈ (alphabet t c).attach, op h r2.le s (letter t c hq d.val d.property) (weight t c (v, w) d.val)
  have small : ‖T v₀ w₀‖ < 1 := by
    have e1 : ‖T v₀ w₀‖ ≤ M * (1 / 2) ^ s := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun d _ => norm_op_le h r2.le s _ _
    have e2 : (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ s' := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
    calc ‖T v₀ w₀‖ ≤ M * (1 / 2) ^ s := e1
      _ ≤ M * (1 / (M + 1)) := by gcongr; exact e2.trans hs'.le
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have aT : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => T p.1.2 p.2) ((z₀, v₀), w₀) := by
    have a1 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.1.2) ((z₀, v₀), w₀) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).analyticAt _
    have a2 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.2) ((z₀, v₀), w₀) := analyticAt_snd
    refine Finset.analyticAt_fun_sum _ fun d _ => ?_
    have hl : l ≠ 1 := hp.out.ne_one
    rcases d with ⟨d, hd⟩
    by_cases d1 : d = 1
    · subst d1
      simp only [weight, ite_true, op_add, op_C_mul]
      exact analyticAt_const.add (a2.smul analyticAt_const)
    · by_cases dl : d = l
      · subst dl
        simp only [weight, d1, ite_true, ite_false, op_C_mul]
        exact a1.smul analyticAt_const
      · simp only [weight, d1, dl, ite_false]
        exact analyticAt_const
  obtain ⟨y, hy⟩ := exists_input t c g h r2 hs
  have unit {v w : ℂ} (hT : ‖T v w‖ < 1) : IsUnit (1 - T v w) := (Units.oneSub (T v w) hT).isUnit
  have a3 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => Ring.inverse (1 - T p.1.2 p.2)) ((z₀, v₀), w₀) :=
    analyticAt_resolvent (A := (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ)) (T := fun p : (ℂ × ℂ) × ℂ => T p.1.2 p.2) aT small
  have a0 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.1.1) ((z₀, v₀), w₀) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).analyticAt _
  have a5 : AnalyticAt ℂ (evalAt ρ s) z₀ := analytic_evalAt h s z₀ (by simpa using r1)
  have a4 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => evalAt ρ s p.1.1) ((z₀, v₀), w₀) :=
    AnalyticAt.comp (g := evalAt ρ s) (f := fun p : (ℂ × ℂ) × ℂ => p.1.1) a5 a0
  have a6 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => Ring.inverse (1 - T p.1.2 p.2) y) ((z₀, v₀), w₀) :=
    ((ContinuousLinearMap.apply ℂ (ℕ →ᵇ ℂ) y).analyticAt _).comp a3
  have a7 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => evalAt ρ s p.1.1 (Ring.inverse (1 - T p.1.2 p.2) y)) ((z₀, v₀), w₀) :=
    analyticAt_apply a4 a6
  refine a7.congr ?_
  have n1 : ∀ᶠ p : (ℂ × ℂ) × ℂ in 𝓝 ((z₀, v₀), w₀), ‖T p.1.2 p.2‖ < 1 :=
    (aT.continuousAt.norm).eventually_lt continuousAt_const small
  have n2 : ∀ᶠ p : (ℂ × ℂ) × ℂ in 𝓝 ((z₀, v₀), w₀), ‖p.1.1‖ < ρ :=
    (show ContinuousAt (fun p : (ℂ × ℂ) × ℂ => ‖p.1.1‖) ((z₀, v₀), w₀) by fun_prop).eventually_lt continuousAt_const r1
  filter_upwards [n1, n2] with p hp1 hp2
  rw [evalAt_apply h s hp2]
  congr 1
  set x := Ring.inverse (1 - T p.1.2 p.2) y with hx
  have e1 : x = y + T p.1.2 p.2 x := by
    have := congrArg (fun S : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) => S y) (Ring.mul_inverse_cancel _ (unit hp1))
    simp only [mul_apply_eq_comp, one_apply_eq_self, _root_.sub_apply, ← hx] at this
    exact sub_eq_iff_eq_add.mp this
  have e2 : ser ρ s x = input t ℂ c g + ∑ d ∈ alphabet t c, (weight t c (p.1.2, p.2) d).toPowerSeries * ex (q * d) (ser ρ s x) := by
    conv_lhs => rw [e1]
    rw [map_add, hy, _root_.sum_apply, map_sum,
      ← Finset.sum_attach (alphabet t c) fun d => (weight t c (p.1.2, p.2) d).toPowerSeries * ex (q * d) (ser ρ s x)]
    congr 1
    exact Finset.sum_congr rfl fun d _ => ser_op h r2.le hs _ _ _
  have e3 := solutionSeries_eq t hq c g p.1.2 p.2
  exact formal_unique (alphabet t c) (fun d hd => letter t c hq d hd) _ _ (by rw [coeff_ser, wt_zero ρ hs]; simp) e3.1 e2 e3.2

theorem eval_liftP (z : ℂ) (p : Polynomial ℚ) : Polynomial.eval z (liftP ℂ p) = Polynomial.aeval z p := by
  rw [liftP, Polynomial.eval_map, Polynomial.aeval_def]

/-- **Existence.** There is one function `Φ(z, v, w)`, holomorphic for `|z| < 1` and all complex `v, w`, that is the solution of (1.2)
around every node. -/
theorem exists_holomorphicSolution (t : Data l q I G) (hq : 2 ≤ q) (c : I) (g : G c) :
    ∃ Φ : ℂ → ℂ → ℂ → ℂ, ∀ (v₀ w₀ : ℂ) (ρ : ℝ), 0 < ρ → HolomorphicSolution t c g v₀ w₀ ρ Φ := by
  refine ⟨fun z v w => fn (solutionSeries t hq c g v w) z, fun v₀ w₀ ρ hρ => ⟨hρ, ?_, ?_, ?_⟩⟩
  · exact fun p hp => analytic_solution t hq c g p (by simpa using hp.1.1)
  · intro v _ w _
    have := (solutionSeries_eq t hq c g v w).1
    simp only [fn_zero, this, map_zero]
  · intro z hz v _ w _
    have hl : l ≠ 1 := hp.out.ne_one
    have n1 : 1 ∉ insert l (t.more c) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hl.symm, fun h1 => absurd ((t.ok c).2.2.2.1 1 h1).1 (lt_irrefl _)⟩
    have n2 : l ∉ t.more c := fun h1 => by
      have := ((t.ok c).2.2.2.1 l h1).2.1
      exact hl (this.eq_one_of_dvd (dvd_mul_left l q))
    have sol := (II107.unique (K := ℂ) t c (v, w) g hq).choose_spec.1
    have e := equation_formal t hq sol 0 0 (show ‖z‖ < 1 by simpa using hz)
    refine (show fn (solutionSeries t hq c g v w) z = _ from e).trans ?_
    change _ + ∑ d ∈ alphabet t c, (Polynomial.aeval z (weight t c (v, w) d) * fn (solutionSeries t hq c g v w) (z ^ (q * d)) + _ + _) = _
    rw [alphabet, Finset.sum_insert n1, Finset.sum_insert n2]
    have w1 : Polynomial.aeval z (weight t c (v, w) 1) = Polynomial.aeval z (t.A c) + w * Polynomial.aeval z (t.D c) := by
      simp [weight, eval_liftP]
    have w2 : Polynomial.aeval z (weight t c (v, w) l) = v * Polynomial.aeval z (t.B c) := by simp [weight, eval_liftP, hl]
    have w3 : ∑ d ∈ t.more c, Polynomial.aeval z (weight t c (v, w) d) * fn (solutionSeries t hq c g v w) (z ^ (q * d)) =
        l * ∑ d ∈ t.more c, Polynomial.aeval z (t.P c d) * fn (solutionSeries t hq c g v w) (z ^ (q * d)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have d1 : d ≠ 1 := fun e => n1 (Finset.mem_insert_of_mem (e ▸ hd))
      have d2 : d ≠ l := fun e => n2 (e ▸ hd)
      simp [weight, eval_liftP, d1, d2, mul_assoc]
    simp only [lt_irrefl, and_false, and_self, ite_true, ite_false, add_zero, mul_one]
    rw [w1, w2, w3]
    ring

/-- **Uniqueness.** Two holomorphic solutions around the same node agree on the disc and the common polydisc. -/
theorem HolomorphicSolution.unique (t : Data l q I G) (hq : 2 ≤ q) {c : I} {g : G c} {v₀ w₀ : ℂ} {ρ ρ' : ℝ} {Φ Φ' : ℂ → ℂ → ℂ → ℂ}
    (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) (h' : HolomorphicSolution t c g v₀ w₀ ρ' Φ') {z v w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hv : v ∈ Metric.ball v₀ (min ρ ρ')) (hw : w ∈ Metric.ball w₀ (min ρ ρ')) : Φ z v w = Φ' z v w := by
  have key {ρ : ℝ} {Φ : ℂ → ℂ → ℂ → ℂ} (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) (hv : v ∈ Metric.ball v₀ ρ)
      (hw : w ∈ Metric.ball w₀ ρ) : Φ z v w = fn (solutionSeries t hq c g v w) z := by
    obtain ⟨r, r0, r1⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hv)
    obtain ⟨r', r0', r1'⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw)
    have s1 := (Metric.ball_subset_ball (min_le_left r r')).trans r1
    have s2 := (Metric.ball_subset_ball (min_le_right r r')).trans r1'
    have h2 : HolomorphicSolution t c g (algebraMap ℂ ℂ v) (algebraMap ℂ ℂ w) (min r r') Φ :=
      ⟨lt_min r0 r0', h.holomorphic.mono (Set.prod_mono (Set.prod_mono subset_rfl s1) s2), fun v hv w hw => h.zero v (s1 hv) w (s2 hw),
        fun z hz v hv w hw => h.equation z hz v (s1 hv) w (s2 hw)⟩
    have sol := (II107.unique (K := ℂ) t c (v, w) g hq).choose_spec.1
    have e := taylor_eq_fn (K := ℂ) t hq (x := (v, w)) sol h2 0 0 hz
    simpa [taylor, solutionSeries] using e
  rw [key h (Metric.ball_subset_ball (min_le_left _ _) hv) (Metric.ball_subset_ball (min_le_left _ _) hw),
    key h' (Metric.ball_subset_ball (min_le_right _ _) hv) (Metric.ball_subset_ball (min_le_right _ _) hw)]

end Existence

end CandidateII.Bridge
