import Core.Defs181
import Mathlib.Analysis.Normed.Ring.InfiniteSum
noncomputable section
namespace II181
open II107 (input)
open PowerSeries II105 II106
variable {K : Type} [Field K] {Ω : Type} [NormedField Ω] [Algebra K Ω]
def term (z : Ω) (f : PowerSeries K) (n : ℕ) := algebraMap K Ω (coeff n f) * z^n
def conv (z : Ω) (f : PowerSeries K) := Summable (fun n => ‖term z f n‖)
def ev (z : Ω) (f : PowerSeries K) := ∑' n, term z f n
variable {f g : PowerSeries K} {z : Ω}
theorem conv.poly (p : Polynomial K) : conv z p.toPowerSeries := by
  apply summable_of_ne_finset_zero (s := p.support)
  intro n hn
  simp [term,Polynomial.coeff_coe,Polynomial.notMem_support_iff.mp hn]
theorem convolution (z : Ω) (f g : PowerSeries K) (n : ℕ) :
    term z (f*g) n = ∑ m ∈ Finset.antidiagonal n, term z f m.1 * term z g m.2 := by
  simp only [term,coeff_mul,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul,← Finset.mem_antidiagonal.mp hm,pow_add]
  ring
theorem conv.mul (hf : conv z f) (hg : conv z g) : conv z (f*g) := by
  unfold conv
  simp_rw [convolution]
  exact summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
theorem ev_mul [CompleteSpace Ω] (hf : conv z f) (hg : conv z g) : ev z (f*g) = ev z f * ev z g := by
  unfold ev
  simp_rw [convolution]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm
theorem conv.pow (hf : conv z f) (k : ℕ) : conv z (f^k) := by
  induction k with
  | zero => simpa using (conv.poly (z := z) (1 : Polynomial K))
  | succ k ih => rw [pow_succ]; exact ih.mul hf


def major (Ω : Type) [NormedField Ω] [Algebra K Ω] (R : ℝ) (f : PowerSeries K) (n : ℕ) :=
  ‖algebraMap K Ω (coeff n f)‖ * R^n
def convR (Ω : Type) [NormedField Ω] [Algebra K Ω] (R : ℝ) (f : PowerSeries K) :=
  Summable (major Ω R f)
variable {R : ℝ}

theorem convR.poly (p : Polynomial K) : convR Ω R p.toPowerSeries := by
  apply summable_of_ne_finset_zero (s := p.support)
  intro n hn
  simp [major,Polynomial.coeff_coe,Polynomial.notMem_support_iff.mp hn]

theorem convR.mul (hf : convR Ω R f) (hg : convR Ω R g) (hR : 0 ≤ R) : convR Ω R (f*g) := by
  have pos (u : PowerSeries K) (n : ℕ) : 0 ≤ major Ω R u n := by unfold major; positivity
  have aux (u : PowerSeries K) (h : convR Ω R u) : Summable (fun n => ‖major Ω R u n‖) := by
    simpa only [Real.norm_of_nonneg (pos u _)] using (show Summable (major Ω R u) from h)
  apply Summable.of_nonneg_of_le (pos _)
    _ (summable_norm_sum_mul_antidiagonal_of_summable_norm (aux f hf) (aux g hg))
  intro n
  apply le_trans _ (Real.le_norm_self _)
  unfold major
  rw [coeff_mul,map_sum]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [map_mul,norm_mul,← Finset.mem_antidiagonal.mp hi,pow_add]
  exact le_of_eq (by ring)
theorem geoR (a : ℕ) (ha : 0 < a) (hR : 0 ≤ R) (hz : R < 1) :
    convR Ω R ((1 - X^a : PowerSeries K)⁻¹) := by
  let f := (1 - X^a : PowerSeries K)⁻¹
  have h : (1 - X^a) * f = 1 := PowerSeries.mul_inv_cancel _ (by simp [ha.ne'])
  rw [sub_mul,one_mul] at h
  have bound (n : ℕ) : ‖algebraMap K Ω (coeff n f)‖ ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have e := congrArg (coeff n) h
      rw [map_sub] at e
      by_cases hn : a ≤ n
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [add_comm,coeff_X_pow_mul,coeff_one,ite_eq_right (by omega),sub_eq_zero] at e
        rw [Nat.add_comm a k,e]
        exact ih k (by omega)
      · have zero : coeff n (X^a * f) = 0 :=
          (X_pow_dvd_iff.mp (dvd_mul_right (X^a) f)) n (by omega)
        rw [zero,sub_zero,coeff_one] at e
        rw [e]
        split <;> simp
  apply Summable.of_nonneg_of_le (fun n => show 0 ≤ major Ω R _ n by unfold major; positivity) _ (summable_geometric_of_lt_one hR hz)
  intro n
  rw [major]
  exact mul_le_of_le_one_left (by positivity) (bound n)

variable [CharZero K] {l q : ℕ} {I : Type} {G : I → Type} (t : Data l q I G)
theorem inputRadius (i : I) (g : G i) (hR : 0 ≤ R) (hz : R < 1) : convR Ω R (input t K i g) := by
  unfold input
  apply convR.mul _ (convR.poly _) hR
  have ha := ((t.ok i).2.2.2.2 g).2.2.1
  simp only [liftP,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,
    Polynomial.coe_pow,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_X]
  generalize t.b i g = b
  induction b with
  | zero => simpa using (convR.poly (Ω := Ω) (R := R) (1 : Polynomial K))
  | succ b ih =>
    rw [pow_succ,PowerSeries.mul_inv_rev]
    exact (geoR _ ha hR hz).mul ih hR

theorem geo (a : ℕ) (ha : 0 < a) (hz : ‖z‖ < 1) :
    conv z ((1 - X^a : PowerSeries K)⁻¹) := by
  let f := (1 - X^a : PowerSeries K)⁻¹
  have h : (1 - X^a) * f = 1 := PowerSeries.mul_inv_cancel _ (by simp [ha.ne'])
  rw [sub_mul,one_mul] at h
  have bound (n : ℕ) : ‖algebraMap K Ω (coeff n f)‖ ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have e := congrArg (coeff n) h
      rw [map_sub] at e
      by_cases hn : a ≤ n
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [add_comm,coeff_X_pow_mul,coeff_one,ite_eq_right (by omega),sub_eq_zero] at e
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
    (h : ∃ A : ℝ, ∀ n : ℕ, ‖algebraMap K Ω (coeff n F)‖ * R^n ≤ A) :
    conv z (theta^[j] F) := by
  obtain ⟨A,hA⟩ := h
  have hp := lt_of_le_of_lt (norm_nonneg _) hz
  have hs := summable_norm_pow_mul_geometric_of_norm_lt_one j
    (r := ‖z‖/R) (by rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one hp).mpr hz)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hs.mul_left A)
  intro n
  simp only [term,coeff_theta_iterate,map_mul,map_pow,map_natCast,norm_mul,norm_pow,
    Real.norm_natCast, Real.norm_of_nonneg (show 0 ≤ ‖z‖/R by positivity)]
  apply le_trans (b := ((n:ℝ)^j * ‖algebraMap K Ω (coeff n F)‖) * ‖z‖^n)
  · gcongr; simpa using (show ‖n • (1:Ω)‖ ≤ (n:ℝ) * ‖(1:Ω)‖ from norm_nsmul_le)
  rw [div_pow]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (hA n) (show 0 ≤ (n:ℝ)^j * ‖z‖^n by positivity)]
