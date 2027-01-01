import ArticleOne.I4BaseJets
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript Finset Filter
open scoped Classical Topology

def germ (f : Series) (z : ℂ) := ∑' n, term f z n
def dt (f : Series) (k n : ℕ) := iteratedDeriv k (fun z => term f z n)

theorem dt_eq (f : Series) (k n : ℕ) (z : ℂ) :
    dt f k n z = embed (PowerSeries.coeff n f) * ((n.descFactorial k : ℂ) * z^(n-k)) := by
  unfold dt term
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_pow]

theorem dt_diff (f : Series) (k n : ℕ) (z : ℂ) :
    HasDerivAt (dt f k n) (dt f (k+1) n z) z := by
  have h : DifferentiableAt ℂ (dt f k n) z := by
    rw [show dt f k n = _ from funext (dt_eq f k n)]
    fun_prop
  simpa only [dt,iteratedDeriv_succ] using h.hasDerivAt

set_option maxHeartbeats 600000 in
theorem dt_bound {f : Series} (conv : ∀ k, Converges (euler k f)) (k : ℕ)
    (r : ℝ) (hr : 0 < r) (lt : r < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n z, z ∈ Metric.ball (0 : ℂ) r → ‖dt f k n z‖ ≤ u n := by
  have s := conv k (r : ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using lt)
  refine ⟨_,s.div_const (r^k),?_⟩
  intro n z hz
  have bound : ‖z‖ ≤ r := (show ‖z‖ < r by simpa using hz).le
  rw [dt_eq,le_div_iff₀ (by positivity)]
  simp only [term,coeffEuler,eulerLet,map_mul,map_pow,map_natCast,norm_mul,norm_pow,
    Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  by_cases h : k ≤ n
  · have a : (n.descFactorial k : ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow n k
    calc
      _ ≤ ‖embed (PowerSeries.coeff n f)‖ * ((n:ℝ)^k * r^(n-k)) * r^k := by gcongr
      _ = (n:ℝ)^k * ‖embed (PowerSeries.coeff n f)‖ * r^n := by
        rw [mul_assoc,mul_assoc,← pow_add,Nat.sub_add_cancel h]
        ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp only [Nat.cast_zero,zero_mul,mul_zero]
    positivity

theorem dt_sum {f : Series} (conv : ∀ k, Converges (euler k f)) (k : ℕ)
    (z : ℂ) (hz : ‖z‖ < 1) : iteratedDeriv k (germ f) z = ∑' n, dt f k n z := by
  induction k generalizing z with
  | zero => simp [dt,germ]
  | succ k ih =>
    obtain ⟨r,zr,lt⟩ := exists_between hz
    have hr := (norm_nonneg z).trans_lt zr
    have mem : z ∈ Metric.ball (0 : ℂ) r := by simpa
    obtain ⟨u,s,b⟩ := dt_bound conv (k+1) r hr lt
    obtain ⟨_,t,a⟩ := dt_bound conv k r hr lt
    have h := hasDerivAt_tsum_of_isPreconnected s Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (fun n y _ => dt_diff f k n y) b mem (Summable.of_norm_bounded t (fun n => a n z mem)) mem
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply h.congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds mem] with w hw
    exact ih w ((show ‖w‖ < r by simpa using hw).trans lt)

theorem falling_eq (n j : ℕ) : falling n j = (n.descFactorial j : K) := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    unfold falling at *
    rw [prod_range_succ,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases h : j ≤ n
    · rw [Nat.cast_sub h,mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

theorem analyticJet {f : Series} (conv : ∀ k, Converges (euler k f)) {x : K} (hx : InDisc x)
    {j : ℕ} {y : ℂ} (v : HasSum (derivativeTerm j f x) y) :
    iteratedDeriv j (germ f) (embed x) = y := by
  rw [dt_sum conv j _ hx.2,← v.tsum_eq]
  apply tsum_congr
  intro n
  rw [dt_eq,derivativeTerm,falling_eq,term,map_inv₀,map_pow,map_natCast]
  by_cases h : j ≤ n
  · have nz : embed x ≠ 0 := (map_ne_zero_iff _ embed.injective).mpr hx.1
    rw [pow_sub₀ _ nz h]
    ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
end I4Base
