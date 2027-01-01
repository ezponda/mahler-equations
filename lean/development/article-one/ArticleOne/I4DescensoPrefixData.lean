import ArticleOne.I4DescensoLocal
namespace I4Descenso
open NumberField Real Finset PowerSeries
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {I : Type} {P : MvPolynomial I ℤ}
  {Q C x w : ℕ} {R : MP I} {Z A : PS}

def placePower (K : Type*) [Field K] [NumberField K] (C : ℕ) := C*(placeDegree K+1)

def AllLocal (K : Type*) [Field K] [NumberField K] (Z A : PS) (B : ℝ) (k : ℕ) : Prop :=
  ∀ n : ℕ, (∀ v : InfinitePlace K, v ((coeff n Z:ℚ):K) + v ((coeff n A:ℚ):K) ≤ B*(1+n:ℝ)^k) ∧
    (∀ v : FinitePlace K, v ((coeff n Z:ℚ):K) + v ((coeff n A:ℚ):K) ≤ B*(1+n:ℝ)^k)

theorem Controlled.localCost (K : Type*) [Field K] [NumberField K] (h : Controlled P Q C Z A)
    (large : 2 ≤ Q) :
    AllLocal K Z A (Real.exp (heightZ P + (2*(placePower K C:ℝ)+1)*log Q)) (placePower K C) := by
  intro n
  let k := placePower K C
  let W := (Q*(n+2))^C
  have pos : 1 ≤ Q := by omega
  have both : ∃ d e : ℕ, 0 < d ∧ d ≤ W ∧ 0 < e ∧ e ≤ W ∧
      Cost d (sizeZ P*W) (coeff n Z) ∧ Cost e (sizeZ P*W) (coeff n A) := by
    obtain ⟨d,dp,bd,z,e,ep,be,a⟩ := h n
    unfold W
    rw [mul_pow]
    have b := Nat.le_mul_of_pos_left ((n+2)^C) (Nat.one_le_pow C Q pos)
    exact ⟨d,e,dp,bd.trans b,ep,be,(z n le_rfl).weaken (Nat.mul_le_mul_left _ b),
      (a n le_rfl).weaken (by rw [mul_assoc])⟩
  obtain ⟨d,e,dp,bd,ep,be,z,a⟩ := both
  let H := max 2 (sizeZ P:ℝ)
  let Y := (Q:ℝ)*(n+2:ℝ)
  have q : (2:ℝ) ≤ Q := by exact_mod_cast large
  have y : 1 ≤ Y := by unfold Y; nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hp : (1:ℝ) ≤ H := one_le_two.trans (le_max_left _ _)
  have scale : (W:ℝ) = Y^C := by simp [W,Y]
  have major : 2*(H*Y^k) ≤ Real.exp (heightZ P + (2*(placePower K C:ℝ)+1)*log Q)*(1+n:ℝ)^k := by
    have qp : (0:ℝ) < Q := by linarith
    have yb : Y ≤ (Q:ℝ)^2*(1+n:ℝ) := by
      unfold Y
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)]) qp.le
    calc
      _ ≤ (Q:ℝ)*(H*((Q:ℝ)^2*(1+n:ℝ))^k) :=
        mul_le_mul q (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) yb k)
          (by linarith)) (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
            qp.le
      _ = _ := by
        change _ = Real.exp (log H + (2*(k:ℝ)+1)*log Q)*(1+n:ℝ)^k
        rw [exp_add,exp_log (by linarith : 0 < H),add_mul,one_mul,exp_add,exp_log qp,
          mul_comm (2:ℝ) (k:ℝ),mul_assoc (k:ℝ) 2,exp_nat_mul,show Real.exp (2*log (Q:ℝ)) = (Q:ℝ)^2 by
            rw [two_mul,exp_add,exp_log qp,sq],mul_pow]
        ring
  constructor
  · intro v
    have b : (↑(sizeZ P*W):ℝ) ≤ H*Y^k := by
      rw [Nat.cast_mul,scale]
      exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ y (Nat.le_mul_of_pos_right _
        (Nat.succ_pos _))) (by positivity) (by linarith)
    exact (add_le_add ((z.arch dp v).trans b) ((a.arch ep v).trans b)).trans
      (by simpa only [two_mul] using major)
  intro v
  have b : (W:ℝ)^placeDegree K ≤ H*Y^k := by
    rw [scale,← pow_mul]
    exact (pow_le_pow_right₀ y (Nat.mul_le_mul_left C (Nat.le_succ (placeDegree K)))).trans
      (le_mul_of_one_le_left (by positivity) hp)
  have le (r : ℕ) (hr : r ≤ W) : (r:ℝ)^placeDegree K ≤ H*Y^k :=
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hr) _).trans b
  exact (add_le_add ((z.finite dp v).trans (le _ bd)) ((a.finite ep v).trans (le _ be))).trans
    (by simpa only [two_mul] using major)
end
end I4Descenso
