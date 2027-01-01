import CandidateII.Bridge.Derivatives

/-!
# Power series solutions and holomorphic solutions on the disc (Article II, Section 1)

`II177.scalar q l b hq A B f` is the formal equation
`f = z/(1-z)^b + A f(z^q) + B f(z^(ql))`, `f(0) = 0`, of the examples of Section 1.

* `fn_equation`: the sum `fn f` of a solution convergent on the disc satisfies the equation there.
* `eqOn_fn`: a function holomorphic on the open unit disc that vanishes at zero and satisfies the
  equation on the disc is the sum of the formal solution.
* `disc_of_data`: the formal solutions with the data of the Main Theorem converge on the disc.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Bridge

open PowerSeries II105 II106 II107

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]

omit [CharZero K] in
theorem differentiableOn_fn {f : PowerSeries K} (hf : Disc f) :
    DifferentiableOn ℂ (fn f) (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  obtain ⟨R, h1, h2⟩ := exists_between hz'
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h1
  have hs := hf (R : ℂ) (by rwa [Complex.norm_real, Real.norm_of_nonneg hR.le])
  have key := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (n : ℕ) (w : ℂ) => algebraMap K ℂ (coeff n f) * w ^ n) (U := Metric.ball 0 R) hs
    (fun n => ((differentiable_id.pow n).const_mul _).differentiableOn) Metric.isOpen_ball
    (fun n w hw => by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      have : ‖w‖ ≤ R := by simpa using (Metric.mem_ball.mp hw).le
      gcongr)
  exact (key.differentiableAt (Metric.isOpen_ball.mem_nhds
    (show z ∈ Metric.ball 0 R by simpa using h1))).differentiableWithinAt

omit [CharZero K] in
theorem fn_zero (f : PowerSeries K) : fn f 0 = algebraMap K ℂ (coeff 0 f) := by
  rw [fn, tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

/-- The value of a polynomial at any complex point. -/
theorem atVal_aeval (z : ℂ) (p : Polynomial K) :
    atVal z p.toPowerSeries (Polynomial.aeval z p) := by
  refine ⟨conv.poly _, ?_⟩
  rw [ev, tsum_eq_sum (s := p.support), Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
    Polynomial.sum_def]
  · simp [term, Polynomial.coeff_coe]
  · intro n hn
    simp [term, Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hn]

/-- The value of the input `z/(1-z)^b`. -/
theorem atVal_input (b : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    atVal z (X * ((1 - X) ^ b)⁻¹ : PowerSeries K) (z / (1 - z) ^ b) := by
  have hc : conv z (((1 - X) ^ b)⁻¹ : PowerSeries K) := by
    induction b with
    | zero => simpa using (conv.poly (z := z) (1 : Polynomial K))
    | succ b ih =>
      rw [pow_succ, PowerSeries.mul_inv_rev]
      refine conv.mul ?_ ih
      simpa using geo (K := K) 1 one_pos hz
  have hX := atVal_aeval z (Polynomial.X : Polynomial K)
  rw [Polynomial.coe_X, Polynomial.aeval_X] at hX
  have hg := hX.mul (⟨hc, rfl⟩ : atVal z (((1 - X) ^ b)⁻¹ : PowerSeries K) _)
  have hp := atVal_aeval z ((1 - Polynomial.X) ^ b : Polynomial K)
  have he : ((1 - X) ^ b : PowerSeries K)⁻¹ * ((1 - Polynomial.X) ^ b : Polynomial K).toPowerSeries
      = 1 := by
    rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    exact PowerSeries.inv_mul_cancel _ (by simp)
  have h1 := ev_mul hc hp.1
  rw [he, hp.2] at h1
  have hone : ev z (1 : PowerSeries K) = 1 := by
    have := (atVal_aeval z (1 : Polynomial K)).2
    simpa using this
  rw [hone] at h1
  simp only [map_pow, map_sub, map_one, Polynomial.aeval_X] at h1
  have hne : (1 - z) ^ b ≠ 0 := right_ne_zero_of_mul (h1 ▸ one_ne_zero)
  have e2 : ev z (((1 - X) ^ b)⁻¹ : PowerSeries K) = ((1 - z) ^ b)⁻¹ :=
    eq_inv_of_mul_eq_one_left h1.symm
  rw [e2, ← div_eq_mul_inv] at hg
  exact hg

variable {q l : ℕ} [hp : Fact l.Prime]

theorem fn_equation {b : ℕ} {hq : 2 ≤ q} {A B : Polynomial K} {f : PowerSeries K}
    (hf : II177.scalar q l b hq A B f) (hd : Disc f) {z : ℂ} (hz : ‖z‖ < 1) :
    fn f z = z / (1 - z) ^ b + (Polynomial.aeval z A * fn f (z ^ q) +
      Polynomial.aeval z B * fn f (z ^ (q * l))) := by
  have hq0 : q ≠ 0 := by omega
  have hql0 : q * l ≠ 0 := Nat.mul_ne_zero hq0 hp.out.ne_zero
  have pw (n : ℕ) (hn : n ≠ 0) : ‖z ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hn
  have h1 : atVal z (expand q hq0 f) (fn f (z ^ q)) :=
    atVal.expandAt q hq0 ⟨hd _ (pw q hq0), rfl⟩
  have h2 : atVal z (expand (q * l) hql0 f) (fn f (z ^ (q * l))) :=
    atVal.expandAt (q * l) hql0 ⟨hd _ (pw _ hql0), rfl⟩
  have h := (atVal_input (K := K) b hz).add
    (((atVal_aeval z A).mul h1).add ((atVal_aeval z B).mul h2))
  have h3 := h.2
  rw [← hf.2] at h3
  exact h3

/-- A function holomorphic on the disc, zero at the origin, with
`W(z) = a(z) W(z^m) + b(z) W(z^n)`, `m, n ≥ 2` and bounded `a, b`, vanishes on the disc. -/
theorem eq_zero_of_homogeneous {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {a b W : ℂ → ℂ} {M : ℝ}
    (ha : ∀ z, ‖z‖ < 1 → ‖a z‖ ≤ M) (hb : ∀ z, ‖z‖ < 1 → ‖b z‖ ≤ M)
    (hd : DifferentiableOn ℂ W (Metric.ball 0 1)) (h0 : W 0 = 0)
    (he : ∀ z, ‖z‖ < 1 → W z = a z * W (z ^ m) + b z * W (z ^ n)) {z : ℂ} (hz : ‖z‖ < 1) :
    W z = 0 := by
  obtain ⟨R, h1, h2⟩ := exists_between hz
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h1
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha 0 (by simp))
  -- a linear bound on the closed disc of radius `R`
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
  have step (k : ℕ) : ∀ w : ℂ, ‖w‖ ≤ R → ‖W w‖ ≤ (2 * M) ^ k * C * ‖w‖ ^ (2 ^ k) := by
    induction k with
    | zero => intro w hw; simpa using base w hw
    | succ k ih =>
      intro w hw
      have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw h2
      have small (r : ℕ) (hr : 2 ≤ r) : ‖W (w ^ r)‖ ≤ (2 * M) ^ k * C * ‖w‖ ^ (2 ^ (k + 1)) := by
        have hle : ‖w ^ r‖ ≤ ‖w‖ ^ 2 := by
          rw [norm_pow]
          exact pow_le_pow_of_le_one (norm_nonneg _) hw1.le hr
        have hle' : ‖w ^ r‖ ≤ R :=
          hle.trans ((pow_le_of_le_one (norm_nonneg _) hw1.le two_ne_zero).trans hw)
        refine (ih _ hle').trans ?_
        rw [pow_succ 2 k, mul_comm (2 ^ k) 2, pow_mul]
        gcongr
      rw [he w hw1]
      calc ‖a w * W (w ^ m) + b w * W (w ^ n)‖
          ≤ ‖a w‖ * ‖W (w ^ m)‖ + ‖b w‖ * ‖W (w ^ n)‖ := by
            rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
        _ ≤ M * ((2 * M) ^ k * C * ‖w‖ ^ (2 ^ (k + 1))) +
              M * ((2 * M) ^ k * C * ‖w‖ ^ (2 ^ (k + 1))) := by
            gcongr
            · exact ha w hw1
            · exact small m hm
            · exact hb w hw1
            · exact small n hn
        _ = (2 * M) ^ (k + 1) * C * ‖w‖ ^ (2 ^ (k + 1)) := by ring
  -- the bound tends to zero
  obtain ⟨s, hs⟩ : ∃ s : ℕ, 2 * M ≤ 2 ^ s := by
    obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (2 * M) (one_lt_two)
    exact ⟨s, hs.le⟩
  have lim : Filter.Tendsto (fun k : ℕ => C * (((2 ^ k : ℕ) : ℝ) ^ s * ‖z‖ ^ (2 ^ k)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one s
      (show |‖z‖| < 1 by rwa [abs_of_nonneg (norm_nonneg _)])).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))
    simpa using h.const_mul C
  have final : ‖W z‖ ≤ 0 := by
    refine ge_of_tendsto' lim (fun k => (step k z h1.le).trans ?_)
    have h3 : (2 * M) ^ k ≤ ((2 ^ k : ℕ) : ℝ) ^ s := by
      calc (2 * M) ^ k ≤ ((2 : ℝ) ^ s) ^ k := by gcongr
        _ = ((2 ^ k : ℕ) : ℝ) ^ s := by push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
    calc (2 * M) ^ k * C * ‖z‖ ^ (2 ^ k) = C * ((2 * M) ^ k * ‖z‖ ^ (2 ^ k)) := by ring
      _ ≤ C * (((2 ^ k : ℕ) : ℝ) ^ s * ‖z‖ ^ (2 ^ k)) := by gcongr
  exact norm_le_zero_iff.mp final

/-- **Holomorphic solutions.** A function holomorphic on the open unit disc, zero at the origin, that
satisfies the equation on the disc is the sum of the formal solution. -/
theorem eqOn_fn {b : ℕ} {hq : 2 ≤ q} {A B : Polynomial K} {f : PowerSeries K}
    (hf : II177.scalar q l b hq A B f) (hd : Disc f) {U : ℂ → ℂ}
    (hU : DifferentiableOn ℂ U (Metric.ball 0 1)) (h0 : U 0 = 0)
    (he : ∀ z, ‖z‖ < 1 → U z = z / (1 - z) ^ b + (Polynomial.aeval z A * U (z ^ q) +
      Polynomial.aeval z B * U (z ^ (q * l)))) : Set.EqOn U (fn f) (Metric.ball 0 1) := by
  have bound (P : Polynomial K) : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖Polynomial.aeval z P‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (P.continuous_aeval (A := ℂ)).continuousOn
    exact ⟨M, fun z hz => hM z (by simpa using hz.le)⟩
  obtain ⟨MA, hA⟩ := bound A
  obtain ⟨MB, hB⟩ := bound B
  intro z hz
  have hql : 2 ≤ q * l := hq.trans (Nat.le_mul_of_pos_right _ hp.out.pos)
  have key := eq_zero_of_homogeneous (W := fun w => U w - fn f w) (M := max MA MB) hq hql
    (fun w hw => (hA w hw).trans (le_max_left _ _)) (fun w hw => (hB w hw).trans (le_max_right _ _))
    (hU.sub (differentiableOn_fn hd)) (by simp [h0, fn_zero, hf.1])
    (fun w hw => by
      rw [he w hw, fn_equation hf hd hw]
      ring) (show ‖z‖ < 1 by simpa using hz)
  exact sub_eq_zero.mp key

/-- Convergence on the disc of the formal solutions of the Main Theorem. -/
theorem disc_of_solves {I : Type} {G : I → Type} (t : Data l q I G) (hq : 2 ≤ q) {i : I} {g : G i}
    {x : K × K} {F : Germ K} (sol : solves t i x g F) (r s : ℕ) : Disc (hassePair r s F) :=
  fun _ hz => converges t i x g F sol hq 0 r s hz

/-- Convergence on the disc for the scalar equations of the examples. -/
theorem disc_of_data {I : Type} {G : I → Type} (t : Data l q I G) (hq : 2 ≤ q) (i : I) (g : G i)
    (x : K × K) (more : t.more i = ∅) (p : t.p i g = Polynomial.X) (a : t.a i g = 1)
    {f : PowerSeries K}
    (hf : II177.scalar q l (t.b i g) hq (weight t i x 1) (weight t i x l) f) : Disc f := by
  obtain ⟨F, hF, -⟩ := II107.unique t i x g hq
  rw [II177.scalar_unique _ _ _ hq _ _ _ _ hf (II177.ofSolves t i g x hq more p a F hF)]
  exact disc_of_solves t hq hF 0 0

end CandidateII.Bridge
