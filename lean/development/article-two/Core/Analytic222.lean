import Core.Row222
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace II222
open II105 II106 II107 II195 PowerSeries Filter
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q : ℕ}

theorem linear (a : K) (h : 1 ≤ ‖algebraMap K ℂ a‖) (z : ℂ) (hz : ‖z‖ < 1) :
    conv z ((X-C a : PowerSeries K)⁻¹) := by
  let f := (X-C a : PowerSeries K)⁻¹
  have n : a ≠ 0 := by intro e; norm_num [e] at h
  have H : (X-C a)*f = 1 := PowerSeries.mul_inv_cancel _ (by simp [n])
  rw [sub_mul] at H
  have bound (i : ℕ) : ‖algebraMap K ℂ (PowerSeries.coeff i f)‖ ≤ 1 := by
    induction i with
    | zero =>
      have e := congrArg (PowerSeries.coeff 0) H
      simp at e
      have b := congrArg (fun t => ‖algebraMap K ℂ t‖) e
      simp [norm_mul] at b
      simp only [coeff_zero_eq_constantCoeff]
      nlinarith [norm_nonneg (algebraMap K ℂ (constantCoeff f))]
    | succ i ih =>
      have e := congrArg (PowerSeries.coeff (i+1)) H
      rw [map_sub,← pow_one X,coeff_X_pow_mul,coeff_C_mul,coeff_one,if_neg (by omega),sub_eq_zero] at e
      rw [e,map_mul,norm_mul] at ih
      nlinarith [norm_nonneg (algebraMap K ℂ (PowerSeries.coeff (i+1) f))]
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro i
  rw [term,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (bound i)

theorem rational (P Q : Polynomial K) (f : PowerSeries K)
    (eq : f * Q.toPowerSeries = P.toPowerSeries)
    (reg : ∀ a : K, ‖algebraMap K ℂ a‖ < 1 → Q.eval a ≠ 0)
    (z : ℂ) (hz : ‖z‖ < 1) : conv z f := by
  have n : Q ≠ 0 := by intro e; simpa [e] using reg 0 (by simp)
  by_cases zero : Q.natDegree = 0
  · have c := reg 0 (by simp)
    rw [Polynomial.eq_C_of_natDegree_eq_zero zero,Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coe_C] at eq
    have e : f = P.toPowerSeries * C (Q.eval 0)⁻¹ := by
      rw [← eq,mul_assoc,← map_mul,mul_inv_cancel₀ c,map_one,mul_one]
    rw [e]
    exact (conv.poly _).mul (valC _ _).1
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root Q (by rw [Polynomial.degree_eq_natDegree n];exact_mod_cast zero)
  obtain ⟨R,e⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have rn := right_ne_zero_of_mul (e ▸ n : (Polynomial.X-Polynomial.C a)*R ≠ 0)
  have he : f * (Polynomial.X-Polynomial.C a).toPowerSeries * R.toPowerSeries = P.toPowerSeries := by
    rw [mul_assoc,← Polynomial.coe_mul,← e,eq]
  have rg (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) : R.eval x ≠ 0 := by
    have b := reg x hx
    rw [e,Polynomial.eval_mul] at b
    exact right_ne_zero_of_mul b
  have ih := rational P R _ he rg z hz
  have a0 : 1 ≤ ‖algebraMap K ℂ a‖ := le_of_not_gt fun h => reg a h ha
  have an : a ≠ 0 := by intro h; norm_num [h] at a0
  rw [Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C] at ih
  simpa only [mul_assoc,PowerSeries.mul_inv_cancel _ (show constantCoeff (X-C a) ≠ 0 by simp [an]),mul_one]
    using ih.mul (linear a a0 z hz)
termination_by Q.natDegree
decreasing_by
  rw [e,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) rn,Polynomial.natDegree_X_sub_C]
  omega
def source (P : Polynomial K × Polynomial K) (z : K) (j : ℕ) :=
  (diff^[j] P).1.eval z / (diff^[j] P).2.eval z
theorem input (P : Polynomial K × Polynomial K) (b : PowerSeries K)
    (eq : b * P.2.toPowerSeries = P.1.toPowerSeries)
    (reg : ∀ a : K, ‖algebraMap K ℂ a‖ < 1 → P.2.eval a ≠ 0)
    (z : K) (hz : disk z) (j : ℕ) :
    atVal (algebraMap K ℂ z) (theta^[j] b) (algebraMap K ℂ (source P z j)) := by
  have hd (a : K) (h : ‖algebraMap K ℂ a‖ < 1) : (diff^[j] P).2.eval a ≠ 0 := by
    induction j with
    | zero => exact reg a h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      simpa [diff] using pow_ne_zero 2 ih
  have cv := rational _ _ _ (thetaRatio P b eq j) hd _ hz.2
  refine ⟨cv,?_⟩
  have e := ev_mul cv (conv.poly (diff^[j] P).2)
  rw [thetaRatio P _ eq,(atVal.poly z _).2,(atVal.poly z _).2] at e
  rw [source,map_div₀]
  exact (eq_div_iff (map_ne_zero_iff _ (algebraMap K ℂ).injective |>.mpr (hd z hz.2))).mpr e.symm
end II222
