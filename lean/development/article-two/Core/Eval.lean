import Core.Solution
import Mathlib.Analysis.Normed.Ring.InfiniteSum
noncomputable section
namespace II107
open PowerSeries II105 II106
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
def term (z : ℂ) (f : PowerSeries K) (n : ℕ) := algebraMap K ℂ (coeff n f) * z^n
def conv (z : ℂ) (f : PowerSeries K) := Summable (fun n => ‖term z f n‖)
def ev (z : ℂ) (f : PowerSeries K) := ∑' n, term z f n
variable {f g : PowerSeries K} {z : ℂ}
theorem conv.poly (p : Polynomial K) : conv z p.toPowerSeries := by
  apply summable_of_ne_finset_zero (s := p.support)
  intro n hn
  simp [term,Polynomial.coeff_coe,Polynomial.notMem_support_iff.mp hn]
theorem convolution (z : ℂ) (f g : PowerSeries K) (n : ℕ) :
    term z (f*g) n = ∑ m ∈ Finset.antidiagonal n, term z f m.1 * term z g m.2 := by
  simp only [term,coeff_mul,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul,← Finset.mem_antidiagonal.mp hm,pow_add]
  ring
theorem conv.mul (hf : conv z f) (hg : conv z g) : conv z (f*g) := by
  unfold conv
  simp_rw [convolution]
  exact summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
theorem ev_mul (hf : conv z f) (hg : conv z g) : ev z (f*g) = ev z f * ev z g := by
  unfold ev
  simp_rw [convolution]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm
theorem conv.pow (hf : conv z f) (k : ℕ) : conv z (f^k) := by
  induction k with
  | zero => simpa using (conv.poly (z := z) (1 : Polynomial K))
  | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem geo (a : ℕ) (ha : 0 < a) (hz : ‖z‖ < 1) :
    conv z ((1 - X^a : PowerSeries K)⁻¹) := by
  let f := (1 - X^a : PowerSeries K)⁻¹
  have h : (1 - X^a) * f = 1 := PowerSeries.mul_inv_cancel _ (by simp [ha.ne'])
  rw [sub_mul,one_mul] at h
  have bound (n : ℕ) : ‖algebraMap K ℂ (coeff n f)‖ ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have e := congrArg (coeff n) h
      rw [map_sub] at e
      by_cases hn : a ≤ n
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [add_comm,coeff_X_pow_mul,coeff_one,if_neg (by omega),sub_eq_zero] at e
        rw [Nat.add_comm a k,e]
        exact ih k (by omega)
      · have zero : coeff n (X^a * f) = 0 :=
          (X_pow_dvd_iff.mp (dvd_mul_right (X^a) f)) n (by omega)
        rw [zero,sub_zero,coeff_one] at e
        rw [e]
        split <;> simp
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro n
  rw [term,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (bound n)

variable {l q : ℕ} [Fact l.Prime] {I : Type} {G : I → Type} (t : Data l q I G)
theorem inputConv (i : I) (g : G i) (hz : ‖z‖ < 1) : conv z (input t K i g) := by
  unfold input
  apply conv.mul _ (conv.poly _)
  have ha := ((t.ok i).2.2.2.2 g).2.2.1
  simp only [liftP,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,
    Polynomial.coe_pow,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_X]
  generalize t.b i g = b
  induction b with
  | zero => simpa using (conv.poly (z := z) (1 : Polynomial K))
  | succ b ih =>
    rw [pow_succ,PowerSeries.mul_inv_rev]
    exact (geo _ ha hz).mul ih

theorem jetSum {F : PowerSeries K} {R : ℝ} (hz : ‖z‖ < R) (j : ℕ)
    (h : ∃ A : ℝ, ∀ n : ℕ, ‖algebraMap K ℂ (coeff n F)‖ * R^n ≤ A) :
    conv z (theta^[j] F) := by
  obtain ⟨A,hA⟩ := h
  have hp := lt_of_le_of_lt (norm_nonneg _) hz
  have hs := summable_norm_pow_mul_geometric_of_norm_lt_one j
    (r := ‖z‖/R) (by rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one hp).mpr hz)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hs.mul_left A)
  intro n
  simp only [term,coeff_theta_iterate,map_mul,map_pow,map_natCast,norm_mul,norm_pow,
    Complex.norm_natCast, Real.norm_natCast, Real.norm_of_nonneg (show 0 ≤ ‖z‖/R by positivity)]
  rw [div_pow]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (hA n) (show 0 ≤ (n:ℝ)^j * ‖z‖^n by positivity)]
