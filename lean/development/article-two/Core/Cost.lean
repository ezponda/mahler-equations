import Core.Certificate
noncomputable section
namespace II108
open Real Finset II105 MvPolynomial
open scoped NumberField Classical
def cost (C L : ℝ) (u b k : ℕ) :=
  C * (1 + u * ∑ h ∈ range k, ((h:ℝ)+1)^b * L^h)

theorem costBound (C L : ℝ) (u b : ℕ) (hc : 1 ≤ C) (hl : 1 ≤ L) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k → cost C L u b k ≤ exp (A*k) := by
  let R := (2:ℝ)^b * L * 2
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hl) (by norm_num)
  let A := C * (1+u) * R
  have hu : (1:ℝ) ≤ 1+u := by simp
  have ha := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hu) hr
  refine ⟨A,lt_of_lt_of_le zero_lt_one ha,fun k hk => ?_⟩
  have two (h : ℕ) : (h:ℝ)+1 ≤ 2^h := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [pow_succ,Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) h]
  have sum : (∑ h ∈ range k, ((h:ℝ)+1)^b * L^h) ≤ R^k := by
    have nonneg : 0 ≤ L := by linarith
    calc
      _ ≤ ∑ _h ∈ range k, ((2:ℝ)^k)^b * L^k := by
        apply sum_le_sum
        intro h hh
        have le := (mem_range.mp hh).le
        have el : (h:ℝ)+1 ≤ (2:ℝ)^k := le_trans (by gcongr) (two k)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) el b) (pow_le_pow_right₀ hl le)
          (by positivity) (by positivity)
      _ = (k:ℝ) * (((2:ℝ)^k)^b * L^k) := by simp
      _ ≤ 2^k * (((2:ℝ)^k)^b * L^k) := mul_le_mul_of_nonneg_right (by linarith [two k]) (by positivity)
      _ = R^k := by unfold R; rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm k b];ring
  have bu : (1:ℝ) + u * (∑ h ∈ range k, ((h:ℝ)+1)^b * L^h) ≤ (1+u) * R^k := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ hr) (mul_le_mul_of_nonneg_left sum (by positivity))
  have cp := one_le_mul_of_one_le_of_one_le hc hu
  calc
    _ ≤ C * ((1+u) * R^k) := mul_le_mul_of_nonneg_left bu (by linarith)
    _ ≤ A^k := by
      unfold A;rw [mul_pow (C * (1+u)) R,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ cp hk) (pow_nonneg (by linarith : 0 ≤ R) _)
    _ ≤ exp (A*k) := by
      rw [mul_comm A,exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp A]) k

variable {K E U : Type} [Field K] [Field E] [NumberField E]
theorem constantCost (T : Tower K U) (ι : E →+* K)
    (P : MvPolynomial (Fin (T.size 0)) K) (hn : P ≠ 0) (hd : P.totalDegree = 0) (k : ℕ) :
    ∃ d : K, d ≠ 0 ∧ ∀ m, ∃ x : 𝓞 E, ι (x:E) = d * (T.push P k).coeff m ∧
      ∀ τ : E →+* ℂ, ‖τ (x:E)‖ ≤ exp (exp ((1:ℝ)*k)) := by
  let c := P.coeff 0
  have he : P = C c := totalDegree_eq_zero_iff_eq_C.mp hd
  have nz : c ≠ 0 := fun h => hn (by rw [he,h,map_zero])
  have eq : T.push P k = C c := by
    induction k with
    | zero => exact he
    | succ k ih => rw [Tower.push,ih,aeval_C]; rfl
  refine ⟨c⁻¹,inv_ne_zero nz,fun m => ?_⟩
  rw [eq,coeff_C]
  split
  · refine ⟨1,by simp [nz],fun τ => ?_⟩
    simpa using Real.one_le_exp (show 0 ≤ exp ((1:ℝ)*k) by positivity)
  · exact ⟨0,by simp,fun τ => by simp;positivity⟩
