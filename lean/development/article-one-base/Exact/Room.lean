import Exact.Norm

/-! Quantitative dominance at a fixed embedding. The cost per free
coefficient is chosen before the polynomial degree and cutoff. -/
noncomputable section
namespace ArticleI
variable {B r : ℝ} {M b : ℕ}

theorem bitBudget (hb : 2 ≤ B) (hr : 0 ≤ r) (lt : r < 1) :
    ∃ b : ℕ, 0 < b ∧ B^2*r^b < 1 := by
  have bp : 0 < B := by linarith
  obtain ⟨n,e⟩ := exists_pow_lt_of_lt_one (show 0 < 1/B^2 by positivity) lt
  refine ⟨n+1,by omega,?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < B^2)).mp
    (lt_of_le_of_lt (pow_le_pow_of_le_one hr lt.le (Nat.le_succ n)) e)

theorem budgetRoom (hr : 0 ≤ r) (lt : r < 1) (pos : 0 < b) (bit : B^2*r^b < 1)
    (C : ℝ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ M : ℕ, N < M → (B^(M^2/b))^2 * C^M * r^(M^2+1) < 1 := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hc) bit
  refine ⟨j*b,?_⟩
  intro M hm
  let L := M^2/b
  have cap : j*M ≤ L := (Nat.le_div_iff_mul_le pos).mpr (by
    rw [mul_right_comm,pow_two]
    exact Nat.mul_le_mul_right M hm.le)
  have cut : b*L ≤ M^2+1 := le_trans (Nat.mul_div_le _ _) (Nat.le_succ _)
  have small := (lt_div_iff₀ hc).mp hj
  calc
    _ ≤ (B^L)^2 * C^M * r^(b*L) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr lt.le cut) (by positivity)
    _ = (B^2*r^b)^L * C^M := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm L 2];ring
    _ ≤ (B^2*r^b)^(j*M) * C^M := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) bit.le cap) (by positivity)
    _ = ((B^2*r^b)^j*C)^M := by rw [pow_mul,← mul_pow]
    _ < 1 := pow_lt_one₀ (by positivity) small (by omega : M ≠ 0)

def Estimate (s : Constants) (B : ℝ) :=
  ∀ n x, Weight s n x → ‖embed x‖ ≤ B^n ∧ (x ≠ 0 → 1 ≤ ‖embed x‖ * B^n)

def Costed (s : Constants) (L k : ℕ) (u : Series) :=
  ∀ t n : ℕ, n < 2^t → Weight s (L+k*t) (PowerSeries.coeff n u)

theorem growthMagnitude {s : Constants} (hb : 2 ≤ B) (bound : Estimate s B)
    {k a L : ℕ} (e : B^k ≤ 2^a) {u : Series} (h : Costed s L k u) (n : ℕ) :
    ‖component u n‖ ≤ B^L*2^a*((n:ℝ)+1)^a ∧
    (PowerSeries.coeff n u ≠ 0 → 1 ≤ ‖component u n‖ * (B^L*2^a*((n:ℝ)+1)^a)) := by
  have bp : 0 < B := by linarith
  let t := Nat.log 2 (n+1)
  have high : n < 2^(t+1) := lt_trans (Nat.lt_succ_self _)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have low : (2:ℝ)^t ≤ (n:ℝ)+1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+1 ≠ 0)
  have room : B^(L+k*(t+1)) ≤ B^L*2^a*((n:ℝ)+1)^a := by
    rw [pow_add,pow_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (pow_le_pow_left₀ (by positivity) e (t+1))
    rw [pow_succ',← pow_mul,mul_comm a t,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) low _) (by positivity)
  have b := bound _ _ (h _ _ high)
  exact ⟨b.1.trans room,fun nz => (b.2 nz).trans (mul_le_mul_of_nonneg_left room (norm_nonneg _))⟩
end ArticleI
