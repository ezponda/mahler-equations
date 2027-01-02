import CandidateII.Bridge.Corollaries

/-!
# The Taylor coefficients in the parameters (Article II, Section 1.1)

In the article `F(z; v, w)` is the solution of (1.2), holomorphic in `z` and in the parameters together, and
`F^{[r,s]} = [u^r η^s] F(z; v+u, w+η)`. In the formal Main Theorem `F` is a power series in `z`, `u`, `η`. This file proves that
the two readings give the same numbers.

* `HolomorphicSolution t c g v₀ w₀ ρ Φ`: `Φ(z, v, w)` is the holomorphic solution of (1.2) for `|z| < 1` and `(v, w)` in the polydisc of
  radius `ρ` around `(v₀, w₀)`.
* `taylor Φ v₀ w₀ r s`: the coefficient of `(v - v₀)^r (w - w₀)^s` in its Taylor expansion, a function of `z`.
* `taylor_eq_fn`: on the disc this function is the sum of the formal series `F^{[r,s]}`.
* `valAt_eq`: the numbers of the Main Theorem are `(θ^j F^{[r,s]})(α^{q^H n})`, `θ = z d/dz`, for the holomorphic solution.
* `main_holomorphic`: the independence assertion of the Main Theorem for the holomorphic solutions.

Proof: the equation is differentiated in the parameters; the difference of the two sides satisfies the homogeneous equation in `z`, by
induction on `r + s`, and vanishes. That a holomorphic solution exists is proved in `CandidateII.Bridge.HolomorphicExists`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Bridge

open Filter Topology

/-- The derivatives in the last variable of an analytic function of several variables are analytic in all of them. -/
theorem analytic_iteratedDeriv_last {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → ℂ → ℂ} {Ω : Set (E × ℂ)}
    (hG : AnalyticOnNhd ℂ (fun p : E × ℂ => G p.1 p.2) Ω) (n : ℕ) :
    AnalyticOnNhd ℂ (fun p : E × ℂ => iteratedDeriv n (G p.1) p.2) Ω := by
  induction n with
  | zero => simpa using hG
  | succ n ih =>
    intro p hp
    have h1 : AnalyticAt ℂ (fun x : E × ℂ =>
        fderiv ℂ (fun p : E × ℂ => iteratedDeriv n (G p.1) p.2) x ((0 : E), (1 : ℂ))) p :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).analyticAt _).comp (ih p hp).fderiv
    refine h1.congr ?_
    filter_upwards [(ih p hp).eventually_analyticAt] with x hx
    rw [iteratedDeriv_succ]
    have h2 : HasDerivAt (fun w : ℂ => (x.1, w)) ((0 : E), (1 : ℂ)) x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
    have h3 := (hx.differentiableAt.hasFDerivAt).comp_hasDerivAt x.2 h2
    exact h3.deriv.symm

/-- The `n`-th derivative of `(a + b w) φ(w)`. -/
theorem iteratedDeriv_affine_mul (a b : ℂ) {φ : ℂ → ℂ} {w : ℂ} (hφ : AnalyticAt ℂ φ w) (n : ℕ) :
    iteratedDeriv n (fun y => (a + b * y) * φ y) w =
      (a + b * w) * iteratedDeriv n φ w + n * b * iteratedDeriv (n - 1) φ w := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    have e : deriv (fun y => (a + b * y) * φ y) =ᶠ[𝓝 w] fun y => b * φ y + (a + b * y) * deriv φ y := by
      filter_upwards [hφ.eventually_analyticAt] with y hy
      have h1 : HasDerivAt (fun y : ℂ => a + b * y) b y := by
        simpa using ((hasDerivAt_id y).const_mul b).const_add a
      exact (h1.mul hy.differentiableAt.hasDerivAt).deriv
    have l : AnalyticAt ℂ (fun y : ℂ => a + b * y) w := by fun_prop
    have h2 : iteratedDeriv n (fun y => b * φ y + (a + b * y) * deriv φ y) w =
        iteratedDeriv n (fun y => b * φ y) w + iteratedDeriv n (fun y => (a + b * y) * deriv φ y) w :=
      iteratedDeriv_add (f := fun y => b * φ y) (g := fun y => (a + b * y) * deriv φ y)
        (analyticAt_const.mul hφ).contDiffAt (l.mul hφ.deriv).contDiffAt
    rw [iteratedDeriv_succ', e.iteratedDeriv_eq, h2, iteratedDeriv_const_mul_field, ih hφ.deriv, iteratedDeriv_succ']
    rcases n with - | n
    · simp; ring
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, iteratedDeriv_succ' (n := n)]
      push_cast
      ring

/-- A function holomorphic on the disc, zero at the origin, with `W(z) = ∑_d a_d(z) W(z^{m_d})`, all `m_d ≥ 2` and
bounded `a_d`, vanishes on the disc. -/
theorem eq_zero_of_homogeneous_sum {ι : Type} (S : Finset ι) {m : ι → ℕ} (hm : ∀ d ∈ S, 2 ≤ m d) {a : ι → ℂ → ℂ}
    (ha : ∀ d ∈ S, ∃ M : ℝ, ∀ z, ‖z‖ < 1 → ‖a d z‖ ≤ M) {W : ℂ → ℂ}
    (hd : DifferentiableOn ℂ W (Metric.ball 0 1)) (h0 : W 0 = 0)
    (he : ∀ z, ‖z‖ < 1 → W z = ∑ d ∈ S, a d z * W (z ^ m d)) {z : ℂ} (hz : ‖z‖ < 1) : W z = 0 := by
  classical
  obtain ⟨M, hM, hM'⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ < 1 → ∑ d ∈ S, ‖a d z‖ ≤ M := by
    choose! M hM using ha
    refine ⟨∑ d ∈ S, M d, Finset.sum_nonneg fun d hd => (norm_nonneg _).trans (hM d hd 0 (by simp)),
      fun z hz => Finset.sum_le_sum fun d hd => hM d hd z hz⟩
  obtain ⟨R, h1, h2⟩ := exists_between hz
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h1
  have hds : DifferentiableOn ℂ (dslope W 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (by simp))).mpr hd
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hds.continuousOn.mono (Metric.closedBall_subset_ball h2))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp [hR.le]))
  have base (w : ℂ) (hw : ‖w‖ ≤ R) : ‖W w‖ ≤ C * ‖w‖ := by
    have e := sub_smul_dslope W 0 w
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at e
    rw [← e, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC w (by simpa using hw)) (norm_nonneg _)
  have step (k : ℕ) : ∀ w : ℂ, ‖w‖ ≤ R → ‖W w‖ ≤ M ^ k * C * ‖w‖ ^ (2 ^ k) := by
    induction k with
    | zero => intro w hw; simpa using base w hw
    | succ k ih =>
      intro w hw
      have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw h2
      have small (r : ℕ) (hr : 2 ≤ r) : ‖W (w ^ r)‖ ≤ M ^ k * C * ‖w‖ ^ (2 ^ (k + 1)) := by
        have hle : ‖w ^ r‖ ≤ ‖w‖ ^ 2 := by
          rw [norm_pow]
          exact pow_le_pow_of_le_one (norm_nonneg _) hw1.le hr
        have hle' : ‖w ^ r‖ ≤ R :=
          hle.trans ((pow_le_of_le_one (norm_nonneg _) hw1.le two_ne_zero).trans hw)
        refine (ih _ hle').trans ?_
        rw [pow_succ 2 k, mul_comm (2 ^ k) 2, pow_mul]
        gcongr
      rw [he w hw1]
      calc ‖∑ d ∈ S, a d w * W (w ^ m d)‖ ≤ ∑ d ∈ S, ‖a d w‖ * (M ^ k * C * ‖w‖ ^ (2 ^ (k + 1))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (small _ (hm d hd)) (norm_nonneg _)
        _ = (∑ d ∈ S, ‖a d w‖) * (M ^ k * C * ‖w‖ ^ (2 ^ (k + 1))) := by rw [Finset.sum_mul]
        _ ≤ M * (M ^ k * C * ‖w‖ ^ (2 ^ (k + 1))) := by
            gcongr
            exact hM' w hw1
        _ = M ^ (k + 1) * C * ‖w‖ ^ (2 ^ (k + 1)) := by ring
  obtain ⟨s, hs⟩ : ∃ s : ℕ, M ≤ 2 ^ s := by
    obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt M (one_lt_two)
    exact ⟨s, hs.le⟩
  have lim : Filter.Tendsto (fun k : ℕ => C * (((2 ^ k : ℕ) : ℝ) ^ s * ‖z‖ ^ (2 ^ k)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one s
      (show |‖z‖| < 1 by rwa [abs_of_nonneg (norm_nonneg _)])).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))
    simpa using h.const_mul C
  have final : ‖W z‖ ≤ 0 := by
    refine ge_of_tendsto' lim (fun k => (step k z h1.le).trans ?_)
    have h3 : M ^ k ≤ ((2 ^ k : ℕ) : ℝ) ^ s := by
      calc M ^ k ≤ ((2 : ℝ) ^ s) ^ k := by gcongr
        _ = ((2 ^ k : ℕ) : ℝ) ^ s := by push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
    calc M ^ k * C * ‖z‖ ^ (2 ^ k) = C * (M ^ k * ‖z‖ ^ (2 ^ k)) := by ring
      _ ≤ C * (((2 ^ k : ℕ) : ℝ) ^ s * ‖z‖ ^ (2 ^ k)) := by gcongr
  exact norm_le_zero_iff.mp final

/-- The `n`-th derivative of a combination with one affine coefficient. -/
theorem iteratedDeriv_combination {ι : Type} (S : Finset ι) (c a b e l : ℂ) (p : ι → ℂ) {φ₁ φ₂ : ℂ → ℂ} {ψ : ι → ℂ → ℂ} {w : ℂ}
    (h1 : AnalyticAt ℂ φ₁ w) (h2 : AnalyticAt ℂ φ₂ w) (h3 : ∀ d ∈ S, AnalyticAt ℂ (ψ d) w) (n : ℕ) :
    iteratedDeriv n (fun y => c + (a + b * y) * φ₁ y + e * φ₂ y + l * ∑ d ∈ S, p d * ψ d y) w =
      (if n = 0 then c else 0) + ((a + b * w) * iteratedDeriv n φ₁ w + n * b * iteratedDeriv (n - 1) φ₁ w) +
        e * iteratedDeriv n φ₂ w + l * ∑ d ∈ S, p d * iteratedDeriv n (ψ d) w := by
  have k1 : AnalyticAt ℂ (fun y : ℂ => (a + b * y) * φ₁ y) w :=
    (show AnalyticAt ℂ (fun y : ℂ => a + b * y) w by fun_prop).mul h1
  have k2 : AnalyticAt ℂ (fun y : ℂ => e * φ₂ y) w := analyticAt_const.mul h2
  have k3 (d : ι) (hd : d ∈ S) : AnalyticAt ℂ (fun y : ℂ => p d * ψ d y) w := analyticAt_const.mul (h3 d hd)
  have k4 : AnalyticAt ℂ (fun y : ℂ => ∑ d ∈ S, p d * ψ d y) w := Finset.analyticAt_fun_sum S k3
  have k5 : AnalyticAt ℂ (fun y : ℂ => l * ∑ d ∈ S, p d * ψ d y) w := analyticAt_const.mul k4
  have k6 : AnalyticAt ℂ (fun y : ℂ => c + (a + b * y) * φ₁ y) w := analyticAt_const.add k1
  have k7 : AnalyticAt ℂ (fun y : ℂ => c + (a + b * y) * φ₁ y + e * φ₂ y) w := k6.add k2
  have e1 := iteratedDeriv_fun_add (n := n) (f := fun y : ℂ => c + (a + b * y) * φ₁ y + e * φ₂ y)
    (g := fun y : ℂ => l * ∑ d ∈ S, p d * ψ d y) k7.contDiffAt k5.contDiffAt
  have e2 := iteratedDeriv_fun_add (n := n) (f := fun y : ℂ => c + (a + b * y) * φ₁ y) (g := fun y : ℂ => e * φ₂ y)
    k6.contDiffAt k2.contDiffAt
  have e3 := iteratedDeriv_fun_add (n := n) (f := fun _ : ℂ => c) (g := fun y : ℂ => (a + b * y) * φ₁ y)
    (x := w) contDiffAt_const k1.contDiffAt
  have e4 : iteratedDeriv n (fun y : ℂ => ∑ d ∈ S, p d * ψ d y) w = ∑ d ∈ S, p d * iteratedDeriv n (ψ d) w := by
    rw [iteratedDeriv_fun_sum fun d hd => (k3 d hd).contDiffAt]
    exact Finset.sum_congr rfl fun d _ => by rw [iteratedDeriv_const_mul_field]
  refine e1.trans ?_
  rw [e2, e3, iteratedDeriv_affine_mul a b h1, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, e4,
    iteratedDeriv_const]

open PowerSeries II105 II106 II107

section Solutions

variable {q l : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}

/-- `Φ(z, v, w)` is **the holomorphic solution of (1.2)** for the index `c` and the input `g = p/(1-z^a)^b`, for `z` in the open unit disc
and `(v, w)` in the polydisc of radius `ρ` around `(v₀, w₀)`: it is holomorphic in the three variables together, it vanishes at `z = 0`
and it satisfies the equation. -/
structure HolomorphicSolution (t : Data l q I G) (c : I) (g : G c) (v₀ w₀ : ℂ) (ρ : ℝ) (Φ : ℂ → ℂ → ℂ → ℂ) : Prop where
  pos : 0 < ρ
  holomorphic : AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × ℂ => Φ p.1.1 p.1.2 p.2) ((Metric.ball 0 1 ×ˢ Metric.ball v₀ ρ) ×ˢ Metric.ball w₀ ρ)
  zero : ∀ v ∈ Metric.ball v₀ ρ, ∀ w ∈ Metric.ball w₀ ρ, Φ 0 v w = 0
  equation : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ v ∈ Metric.ball v₀ ρ, ∀ w ∈ Metric.ball w₀ ρ,
    Φ z v w = Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g +
      (Polynomial.aeval z (t.A c) + w * Polynomial.aeval z (t.D c)) * Φ (z ^ q) v w +
      v * Polynomial.aeval z (t.B c) * Φ (z ^ (q * l)) v w +
      l * ∑ d ∈ t.more c, Polynomial.aeval z (t.P c d) * Φ (z ^ (q * d)) v w

/-- The coefficient of `(v - v₀)^r (w - w₀)^s` in the Taylor expansion of `Φ(z, ·, ·)` at `(v₀, w₀)`, for `Φ` holomorphic near that point. -/
def taylor (Φ : ℂ → ℂ → ℂ → ℂ) (v₀ w₀ : ℂ) (r s : ℕ) (z : ℂ) : ℂ :=
  ((r.factorial : ℂ) * s.factorial)⁻¹ * iteratedDeriv r (fun v => iteratedDeriv s (Φ z v) w₀) v₀

namespace HolomorphicSolution

variable {t : Data l q I G} {c : I} {g : G c} {v₀ w₀ : ℂ} {ρ : ℝ} {Φ : ℂ → ℂ → ℂ → ℂ}

omit hp in
theorem analytic_inner (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) (s : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => iteratedDeriv s (Φ p.1 p.2) w₀) (Metric.ball 0 1 ×ˢ Metric.ball v₀ ρ) := by
  have h1 := analytic_iteratedDeriv_last (G := fun x : ℂ × ℂ => Φ x.1 x.2) h.holomorphic s
  intro p hp
  have h2 : AnalyticAt ℂ (fun x : ℂ × ℂ => (x, w₀)) p := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (f := fun x : ℂ × ℂ => (x, w₀)) (h1 (p, w₀) ⟨hp, Metric.mem_ball_self h.pos⟩) h2

omit hp in
theorem analytic_outer (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) (r s : ℕ) :
    AnalyticOnNhd ℂ (fun z : ℂ => iteratedDeriv r (fun v => iteratedDeriv s (Φ z v) w₀) v₀) (Metric.ball 0 1) := by
  have h1 := analytic_iteratedDeriv_last (G := fun z v => iteratedDeriv s (Φ z v) w₀) (h.analytic_inner s) r
  intro z hz
  have h2 : AnalyticAt ℂ (fun x : ℂ => (x, v₀)) z := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (f := fun x : ℂ => (x, v₀)) (h1 (z, v₀) ⟨hz, Metric.mem_ball_self h.pos⟩) h2

omit hp in
theorem differentiableOn_taylor (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) (r s : ℕ) :
    DifferentiableOn ℂ (taylor Φ v₀ w₀ r s) (Metric.ball 0 1) :=
  (h.analytic_outer r s).differentiableOn.const_mul _

omit hp in
theorem slice_w (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) {z v : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hv : v ∈ Metric.ball v₀ ρ) : AnalyticAt ℂ (Φ z v) w₀ :=
  AnalyticAt.comp (f := fun w : ℂ => ((z, v), w)) (h.holomorphic ((z, v), w₀) ⟨⟨hz, hv⟩, Metric.mem_ball_self h.pos⟩)
    (analyticAt_const.prod analyticAt_id)

omit hp in
theorem slice_v (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) (s : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ (fun v => iteratedDeriv s (Φ z v) w₀) v₀ :=
  AnalyticAt.comp (f := fun v : ℂ => (z, v)) (h.analytic_inner s (z, v₀) ⟨hz, Metric.mem_ball_self h.pos⟩)
    (analyticAt_const.prod analyticAt_id)

omit hp in
theorem taylor_zero (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) (r s : ℕ) : taylor Φ v₀ w₀ r s 0 = 0 := by
  have e : (fun v => iteratedDeriv s (Φ 0 v) w₀) =ᶠ[𝓝 v₀] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds v₀ h.pos] with v hv
    have e' : Φ 0 v =ᶠ[𝓝 w₀] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds w₀ h.pos] with w hw
      exact h.zero v hv w hw
    rw [e'.iteratedDeriv_eq, iteratedDeriv_fun_const_zero]
  rw [taylor, e.iteratedDeriv_eq, iteratedDeriv_fun_const_zero, mul_zero]

theorem pow_mem (hq : 2 ≤ q) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {d : ℕ} (hd : d ≠ 0) :
    z ^ (q * d) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz (Nat.mul_ne_zero (by omega) hd)

/-- The equation for the derivatives in `w`. -/
theorem equation_w (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) (hq : 2 ≤ q) (s : ℕ) {z v : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hv : v ∈ Metric.ball v₀ ρ) :
    iteratedDeriv s (Φ z v) w₀ = (if s = 0 then Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g else 0) +
      ((Polynomial.aeval z (t.A c) + Polynomial.aeval z (t.D c) * w₀) * iteratedDeriv s (Φ (z ^ q) v) w₀ +
        s * Polynomial.aeval z (t.D c) * iteratedDeriv (s - 1) (Φ (z ^ q) v) w₀) +
      v * Polynomial.aeval z (t.B c) * iteratedDeriv s (Φ (z ^ (q * l)) v) w₀ +
      l * ∑ d ∈ t.more c, Polynomial.aeval z (t.P c d) * iteratedDeriv s (Φ (z ^ (q * d)) v) w₀ := by
  have z1 : z ^ q ∈ Metric.ball (0 : ℂ) 1 := by simpa using pow_mem hq hz one_ne_zero
  have pos (d : ℕ) (hd : d ∈ t.more c) : d ≠ 0 := by
    have := ((t.ok c).2.2.2.1 d hd).1
    omega
  rw [← iteratedDeriv_combination (t.more c) _ _ _ _ _ _ (h.slice_w z1 hv) (h.slice_w (pow_mem hq hz hp.out.ne_zero) hv)
    (fun d hd => h.slice_w (pow_mem hq hz (pos d hd)) hv) s]
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Metric.ball_mem_nhds w₀ h.pos] with w hw
  rw [h.equation z hz v hv w hw]
  ring

/-- The equation for the Taylor coefficients. -/
theorem equation_taylor (h : HolomorphicSolution t c g v₀ w₀ ρ Φ) (hq : 2 ≤ q) (r s : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    taylor Φ v₀ w₀ r s z = (if r = 0 ∧ s = 0 then Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g else 0) +
      ((Polynomial.aeval z (t.A c) + w₀ * Polynomial.aeval z (t.D c)) * taylor Φ v₀ w₀ r s (z ^ q) +
        (if 0 < s then Polynomial.aeval z (t.D c) * taylor Φ v₀ w₀ r (s - 1) (z ^ q) else 0)) +
      (v₀ * Polynomial.aeval z (t.B c) * taylor Φ v₀ w₀ r s (z ^ (q * l)) +
        (if 0 < r then Polynomial.aeval z (t.B c) * taylor Φ v₀ w₀ (r - 1) s (z ^ (q * l)) else 0)) +
      ∑ d ∈ t.more c, l * Polynomial.aeval z (t.P c d) * taylor Φ v₀ w₀ r s (z ^ (q * d)) := by
  have z1 : z ^ q ∈ Metric.ball (0 : ℂ) 1 := by simpa using pow_mem hq hz one_ne_zero
  have pos (d : ℕ) (hd : d ∈ t.more c) : d ≠ 0 := by
    have := ((t.ok c).2.2.2.1 d hd).1
    omega
  set A := Polynomial.aeval z (t.A c) with hA
  set B := Polynomial.aeval z (t.B c) with hB
  set D := Polynomial.aeval z (t.D c) with hD
  set γ := Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g with hγ
  let S (s : ℕ) (x v : ℂ) := iteratedDeriv s (Φ x v) w₀
  have k1 := h.slice_v s z1
  have k2 := h.slice_v (s - 1) z1
  have k3 : AnalyticAt ℂ (fun v => (A + D * w₀) * S s (z ^ q) v + s * D * S (s - 1) (z ^ q) v) v₀ :=
    (analyticAt_const.mul k1).add (analyticAt_const.mul k2)
  have e1 : iteratedDeriv r (fun v => (A + D * w₀) * S s (z ^ q) v + s * D * S (s - 1) (z ^ q) v) v₀ =
      (A + D * w₀) * iteratedDeriv r (S s (z ^ q)) v₀ + s * D * iteratedDeriv r (S (s - 1) (z ^ q)) v₀ := by
    rw [iteratedDeriv_fun_add (f := fun v => (A + D * w₀) * S s (z ^ q) v) (g := fun v => s * D * S (s - 1) (z ^ q) v)
      (analyticAt_const.mul k1).contDiffAt (analyticAt_const.mul k2).contDiffAt, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
  have e2 := iteratedDeriv_combination (t.more c) (if s = 0 then γ else 0) 0 B 1 l (fun d => Polynomial.aeval z (t.P c d))
    (h.slice_v s (pow_mem hq hz hp.out.ne_zero)) k3 (fun d hd => h.slice_v s (pow_mem hq hz (pos d hd))) r
  have ev : S s z =ᶠ[𝓝 v₀] fun y => (if s = 0 then γ else 0) + (0 + B * y) * iteratedDeriv s (Φ (z ^ (q * l)) y) w₀ +
      1 * ((A + D * w₀) * S s (z ^ q) y + s * D * S (s - 1) (z ^ q) y) +
      l * ∑ d ∈ t.more c, Polynomial.aeval z (t.P c d) * iteratedDeriv s (Φ (z ^ (q * d)) y) w₀ := by
    filter_upwards [Metric.ball_mem_nhds v₀ h.pos] with v hv
    refine (h.equation_w hq s hz hv).trans ?_
    simp only [S]
    ring
  have e3 := (ev.iteratedDeriv_eq r).trans e2
  have fr : ((r.factorial : ℂ)) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have fs : ((s.factorial : ℂ)) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
  have e4 : (if 0 < s then D * taylor Φ v₀ w₀ r (s - 1) (z ^ q) else 0) =
      ((r.factorial : ℂ) * s.factorial)⁻¹ * (s * D * iteratedDeriv r (S (s - 1) (z ^ q)) v₀) := by
    rcases s with - | s
    · simp
    · have fs' : ((s.factorial : ℂ)) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
      have s1 : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast s.succ_ne_zero
      simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel, taylor, Nat.factorial_succ, S]
      push_cast
      field_simp
  have e5 : (if 0 < r then B * taylor Φ v₀ w₀ (r - 1) s (z ^ (q * l)) else 0) =
      ((r.factorial : ℂ) * s.factorial)⁻¹ * (r * B * iteratedDeriv (r - 1) (S s (z ^ (q * l))) v₀) := by
    rcases r with - | r
    · simp
    · have fr' : ((r.factorial : ℂ)) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have r1 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
      simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel, taylor, Nat.factorial_succ, S]
      push_cast
      field_simp
  have e6 : (if r = 0 ∧ s = 0 then γ else 0) = ((r.factorial : ℂ) * s.factorial)⁻¹ * (if r = 0 then (if s = 0 then γ else 0) else 0) := by
    by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [hr, hs]
  rw [e4, e5, e6]
  simp only [taylor]
  rw [show iteratedDeriv r (fun v => iteratedDeriv s (Φ z v) w₀) v₀ = iteratedDeriv r (S s z) v₀ from rfl, e3, e1]
  simp only [S, mul_add, Finset.mul_sum]
  have e7 : ∑ d ∈ t.more c, ((r.factorial : ℂ) * s.factorial)⁻¹ * (l * (Polynomial.aeval z (t.P c d) *
      iteratedDeriv r (fun v => iteratedDeriv s (Φ (z ^ (q * d)) v) w₀) v₀)) = ∑ d ∈ t.more c, l * Polynomial.aeval z (t.P c d) *
      (((r.factorial : ℂ) * s.factorial)⁻¹ * iteratedDeriv r (fun v => iteratedDeriv s (Φ (z ^ (q * d)) v) w₀) v₀) :=
    Finset.sum_congr rfl fun d _ => by ring
  rw [e7]
  ring

end HolomorphicSolution
end Solutions

section Comparison

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {q l : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}

theorem aeval_liftP (z : ℂ) (p : Polynomial ℚ) : Polynomial.aeval z (liftP K p) = Polynomial.aeval z p := by
  rw [liftP]
  exact Polynomial.aeval_map_algebraMap K z p

/-- The value of the input `p/(1-z^a)^b`. -/
theorem atVal_inputs (t : Data l q I G) (c : I) (g : G c) {z : ℂ} (hz : ‖z‖ < 1) :
    atVal z (input t K c g) (Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g) := by
  have h1 := inputConv (K := K) t c g hz
  have h2 := atVal_aeval (K := K) z (liftP K ((1 - Polynomial.X ^ t.a c g) ^ t.b c g))
  have h3 := atVal_aeval (K := K) z (liftP K (t.p c g))
  have u : (liftP K ((1 - Polynomial.X ^ t.a c g) ^ t.b c g)).toPowerSeries * input t K c g = (liftP K (t.p c g)).toPowerSeries := by
    rw [input, ← mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [denom]; exact one_ne_zero), one_mul]
  have h4 := ev_mul h2.1 h1
  rw [u, h3.2, h2.2, aeval_liftP, aeval_liftP] at h4
  have ha := ((t.ok c).2.2.2.2 g).2.2.1
  have ne : (1 : ℂ) - z ^ t.a c g ≠ 0 := by
    intro e
    have : ‖z ^ t.a c g‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz ha.ne'
    rw [← sub_eq_zero.mp e, norm_one] at this
    exact lt_irrefl _ this
  refine ⟨h1, ?_⟩
  rw [eq_div_iff (pow_ne_zero _ ne), h4]
  simp [mul_comm]

/-- The equation for the sums of the formal Taylor coefficients. -/
theorem equation_formal (t : Data l q I G) (hq : 2 ≤ q) {c : I} {g : G c} {x : K × K} {F : Germ K} (sol : solves t c x g F)
    (r s : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    fn (hassePair r s F) z = (if r = 0 ∧ s = 0 then Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g else 0) +
      ∑ d ∈ alphabet t c, (Polynomial.aeval z (weight t c x d) * fn (hassePair r s F) (z ^ (q * d)) +
        (if d = l ∧ 0 < r then Polynomial.aeval z (t.B c) * fn (hassePair (r - 1) s F) (z ^ (q * d)) else 0) +
        (if d = 1 ∧ 0 < s then Polynomial.aeval z (t.D c) * fn (hassePair r (s - 1) F) (z ^ (q * d)) else 0)) := by
  have key : atVal z ((if r = 0 ∧ s = 0 then input t K c g else 0) +
      ∑ d ∈ alphabet t c, hassePair r s (branch t c x d * II106.subst (q * d) F)) ((if r = 0 ∧ s = 0 then Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g else 0) +
      ∑ d ∈ alphabet t c, (Polynomial.aeval z (weight t c x d) * fn (hassePair r s F) (z ^ (q * d)) +
        (if d = l ∧ 0 < r then Polynomial.aeval z (t.B c) * fn (hassePair (r - 1) s F) (z ^ (q * d)) else 0) +
        (if d = 1 ∧ 0 < s then Polynomial.aeval z (t.D c) * fn (hassePair r (s - 1) F) (z ^ (q * d)) else 0))) := by
    apply atVal.add
    · split
      · exact atVal_inputs t c g hz
      · exact atVal.zero
    apply atVal.sum
    intro d hd
    have nz : q * d ≠ 0 := by
      have := letter t c hq d hd
      omega
    have val (r s : ℕ) : atVal z (hassePair r s (II106.subst (q * d) F)) (fn (hassePair r s F) (z ^ (q * d))) := by
      rw [II106.subst, dite_eq_left nz, hasse_expandParameters]
      refine atVal.expandAt (q * d) nz ⟨disc_of_solves t hq sol r s _ ?_, rfl⟩
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz nz
    rw [pairBranch]
    refine ((atVal_aeval z _).mul (val r s)).add ?_ |>.add ?_
    · split
      · rw [← aeval_liftP (K := K)]
        exact (atVal_aeval z _).mul (val (r - 1) s)
      · exact atVal.zero
    · split
      · rw [← aeval_liftP (K := K)]
        exact (atVal_aeval z _).mul (val r (s - 1))
      · exact atVal.zero
  rw [← pairEq t c x g F sol r s] at key
  exact key.2

/-- **The formal Taylor coefficients are those of the holomorphic solution.** If `F` is the formal solution of (1.2) at the node
`(v, w)` and `Φ` the holomorphic one around it, then on the disc the sum of the series `F^{[r,s]}` is the coefficient of
`(v' - v)^r (w' - w)^s` in the Taylor expansion of `Φ(z, v', w')`. -/
theorem taylor_eq_fn (t : Data l q I G) (hq : 2 ≤ q) {c : I} {g : G c} {x : K × K} {F : Germ K} (sol : solves t c x g F)
    {ρ : ℝ} {Φ : ℂ → ℂ → ℂ → ℂ} (h : HolomorphicSolution t c g (algebraMap K ℂ x.1) (algebraMap K ℂ x.2) ρ Φ) (r s : ℕ) :
    Set.EqOn (taylor Φ (algebraMap K ℂ x.1) (algebraMap K ℂ x.2) r s) (fn (hassePair r s F)) (Metric.ball 0 1) := by
  induction hn : r + s using Nat.strong_induction_on generalizing r s with
  | _ n ih =>
    intro z hz
    have hl : l ≠ 1 := hp.out.ne_one
    have n1 : 1 ∉ insert l (t.more c) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hl.symm, fun h1 => absurd ((t.ok c).2.2.2.1 1 h1).1 (lt_irrefl _)⟩
    have n2 : l ∉ t.more c := fun h1 => by
      have := ((t.ok c).2.2.2.1 l h1).2.1
      exact hl (this.eq_one_of_dvd (dvd_mul_left l q))
    have bd (p : Polynomial K) : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖Polynomial.aeval z p‖ ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        (p.continuous_aeval (A := ℂ)).continuousOn
      exact ⟨M, fun z hz => hM z (by simpa using hz.le)⟩
    refine sub_eq_zero.mp (eq_zero_of_homogeneous_sum (alphabet t c) (m := fun d => q * d)
      (a := fun d z => Polynomial.aeval z (weight t c x d))
      (W := fun z => taylor Φ (algebraMap K ℂ x.1) (algebraMap K ℂ x.2) r s z - fn (hassePair r s F) z)
      (fun d hd => letter t c hq d hd) (fun d _ => bd _)
      ((h.differentiableOn_taylor r s).sub (differentiableOn_fn (disc_of_solves t hq sol r s)))
      (by simp [h.taylor_zero, fn_zero, sol.1 r s]) (fun y hy => ?_) (by simpa using hz))
    have hy' : y ∈ Metric.ball (0 : ℂ) 1 := by simpa using hy
    have y1 : y ^ q ∈ Metric.ball (0 : ℂ) 1 := by simpa using HolomorphicSolution.pow_mem hq hy' one_ne_zero
    have y2 := HolomorphicSolution.pow_mem hq hy' hp.out.ne_zero
    have ne1 (d : ℕ) (hd : d ∈ t.more c) : d ≠ 1 := fun e => n1 (Finset.mem_insert_of_mem (e ▸ hd))
    have nel (d : ℕ) (hd : d ∈ t.more c) : d ≠ l := fun e => n2 (e ▸ hd)
    have i1 : (if 0 < s then Polynomial.aeval y (t.D c) * taylor Φ (algebraMap K ℂ x.1) (algebraMap K ℂ x.2) r (s - 1) (y ^ q) else 0) =
        if 0 < s then Polynomial.aeval y (t.D c) * fn (hassePair r (s - 1) F) (y ^ q) else 0 := by
      split
      · rw [ih (r + (s - 1)) (by omega) r (s - 1) rfl y1]
      · rfl
    have i2 : (if 0 < r then Polynomial.aeval y (t.B c) * taylor Φ (algebraMap K ℂ x.1) (algebraMap K ℂ x.2) (r - 1) s (y ^ (q * l)) else 0) =
        if 0 < r then Polynomial.aeval y (t.B c) * fn (hassePair (r - 1) s F) (y ^ (q * l)) else 0 := by
      split
      · rw [ih ((r - 1) + s) (by omega) (r - 1) s rfl y2]
      · rfl
    rw [h.equation_taylor hq r s hy', equation_formal t hq sol r s hy, i1, i2, alphabet, Finset.sum_insert n1, Finset.sum_insert n2,
      Finset.sum_insert n1, Finset.sum_insert n2]
    have w1 : Polynomial.aeval y (weight t c x 1) = Polynomial.aeval y (t.A c) + algebraMap K ℂ x.2 * Polynomial.aeval y (t.D c) := by
      simp [weight, aeval_liftP]
    have w2 : Polynomial.aeval y (weight t c x l) = algebraMap K ℂ x.1 * Polynomial.aeval y (t.B c) := by
      simp [weight, aeval_liftP, hl]
    have w3 : ∑ d ∈ t.more c, (Polynomial.aeval y (weight t c x d) * fn (hassePair r s F) (y ^ (q * d)) +
        (if d = l ∧ 0 < r then Polynomial.aeval y (t.B c) * fn (hassePair (r - 1) s F) (y ^ (q * d)) else 0) +
        (if d = 1 ∧ 0 < s then Polynomial.aeval y (t.D c) * fn (hassePair r (s - 1) F) (y ^ (q * d)) else 0)) =
        ∑ d ∈ t.more c, l * Polynomial.aeval y (t.P c d) * fn (hassePair r s F) (y ^ (q * d)) :=
      Finset.sum_congr rfl fun d hd => by simp [weight, aeval_liftP, ne1 d hd, nel d hd]
    have w4 : ∑ d ∈ t.more c, Polynomial.aeval y (weight t c x d) * (taylor Φ (algebraMap K ℂ x.1) (algebraMap K ℂ x.2) r s (y ^ (q * d)) -
        fn (hassePair r s F) (y ^ (q * d))) = ∑ d ∈ t.more c, l * Polynomial.aeval y (t.P c d) * taylor Φ (algebraMap K ℂ x.1) (algebraMap K ℂ x.2) r s (y ^ (q * d)) -
        ∑ d ∈ t.more c, l * Polynomial.aeval y (t.P c d) * fn (hassePair r s F) (y ^ (q * d)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d hd => by simp [weight, aeval_liftP, ne1 d hd, nel d hd]; ring
    rw [w3, w4, w1, w2]
    simp only [mul_one, true_and, hl, hl.symm, false_and, ite_false, add_zero]
    ring

end Comparison

section Values

/-- The Euler derivative `z d/dz` of a function of one complex variable. -/
def eulerDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

theorem eulerDeriv_congr {f g : ℂ → ℂ} (h : Set.EqOn f g (Metric.ball 0 1)) (j : ℕ) :
    Set.EqOn (eulerDeriv^[j] f) (eulerDeriv^[j] g) (Metric.ball 0 1) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eulerDeriv, eulerDeriv,
      (ih.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)).deriv_eq]

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]

theorem atVal_theta {f : PowerSeries K} (hf : Disc f) {z : ℂ} (hz : ‖z‖ < 1) : atVal z (theta f) (eulerDeriv (fn f) z) := by
  have h1 := atVal_aeval z (Polynomial.X : Polynomial K)
  rw [Polynomial.coe_X, Polynomial.aeval_X] at h1
  have h2 : atVal z (derivative f) (deriv (fn f) z) := ⟨disc_derivative hf z hz, (deriv_fn hf hz).symm⟩
  exact h1.mul h2

/-- On the disc, the sum of `θ^j f` is the `j`-th Euler derivative of the sum of `f`. -/
theorem fn_theta_iterate {f : PowerSeries K} (hf : Disc f) (j : ℕ) :
    Disc (theta^[j] f) ∧ Set.EqOn (fn (theta^[j] f)) (eulerDeriv^[j] (fn f)) (Metric.ball 0 1) := by
  induction j with
  | zero => exact ⟨hf, fun _ _ => rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨fun z hz => (atVal_theta ih.1 hz).1, fun z hz => ?_⟩
    rw [eulerDeriv, ← (ih.2.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)).deriv_eq]
    exact (atVal_theta ih.1 (by simpa using hz)).2

variable {q l : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}

/-- **The observed numbers are those of the holomorphic solution**: the sum of the series `θ^j F^{[r,s]}` at `α^{q^H n}` is the value there of
the `j`-th Euler derivative of the Taylor coefficient of order `(r, s)` in the parameters. -/
theorem valAt_eq (t : Data l q I G) (hq : 2 ≤ q) (N : I → Set (K × K)) (α : K) (hα : ‖algebraMap K ℂ α‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (H : ℕ) (b : Block N) (g : G b.1) (n j r s : ℕ) (hn : 0 < n ∧ Nat.Coprime n q)
    (sol : solves t b.1 b.2.val g (F b g)) {ρ : ℝ} {Φ : ℂ → ℂ → ℂ → ℂ}
    (h : HolomorphicSolution t b.1 g (algebraMap K ℂ b.2.val.1) (algebraMap K ℂ b.2.val.2) ρ Φ) :
    II106.valAt (q := q) N α F H ⟨⟨b, g, n, j, r, s⟩, hn⟩ =
      eulerDeriv^[j] (taylor Φ (algebraMap K ℂ b.2.val.1) (algebraMap K ℂ b.2.val.2) r s) (algebraMap K ℂ α ^ (q ^ H * n)) := by
  have hz : algebraMap K ℂ α ^ (q ^ H * n) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hα (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) hn.1.ne')
  rw [eulerDeriv_congr (taylor_eq_fn t hq sol h r s) j hz, ← (fn_theta_iterate (disc_of_solves t hq sol r s) j).2 hz]
  simp only [II106.valAt, fn, pow_mul]

/-- **Main Theorem, independence, for the holomorphic solutions** (label `ext:class`, first assertion). `Φ b g` is the solution of (1.2), holomorphic
in `z` and in the parameters, around the node of `b`; `taylor` is its coefficient `F^{[r,s]}` and `eulerDeriv` is `θ = z d/dz`. -/
theorem main_holomorphic {C L : Type} [Field C] [IsAlgClosed C] [CharP C l] [NormedField L] [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]
    (t : Data l q I G) (N : I → Set (K × K)) (j : K →+* L) (α : K) (hq : 2 ≤ q) (hql : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1) (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (ρ : ∀ b : Block N, G b.1 → ℝ) (Φ : ∀ b : Block N, G b.1 → ℂ → ℂ → ℂ → ℂ)
    (sol : ∀ b g, HolomorphicSolution t b.1 g (algebraMap K ℂ b.2.val.1) (algebraMap K ℂ b.2.val.2) (ρ b g) (Φ b g))
    (piv : ∀ b, pivot t N α 0 b) :
    AlgebraicIndependent K (fun z : Index q G N =>
      eulerDeriv^[z.val.2.2.2.1] (taylor (Φ z.val.1 z.val.2.1) (algebraMap K ℂ z.val.1.2.val.1) (algebraMap K ℂ z.val.1.2.val.2)
        z.val.2.2.2.2.1 z.val.2.2.2.2.2) (algebraMap K ℂ α ^ z.val.2.2.1)) := by
  choose F hF _ using fun (b : Block N) (g : G b.1) => II107.unique (K := K) t b.1 b.2.val g hq
  have h := (II204.main204 t N j α hq hql test ha hz nodes F hF).1 piv
  convert h using 1
  funext z
  obtain ⟨⟨b, g, n, k, r, s⟩, hn⟩ := z
  rw [valAt_eq t hq N α hz F 0 b g n k r s hn (hF b g) (sol b g), pow_zero, one_mul]

end Values

end CandidateII.Bridge
