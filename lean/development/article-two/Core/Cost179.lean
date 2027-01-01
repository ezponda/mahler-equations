import Core.Main159
noncomputable section
namespace II179
open II156 Real
def delta (l B M N n : ℕ) := (n+1)*cap l B M N+2

theorem cost (l B W : ℕ) [hp : Fact l.Prime] :
    ∃ c : ℝ, ∀ M N n : ℕ, n ≤ W*M*N →
      log (delta l B M N n) ≤ c*((N:ℝ)+log (2+M)) := by
  let c := log 3 + log (W+1 : ℝ) + log (B+1 : ℝ)
  refine ⟨c / log 2 + 2 + 2*log l,?_⟩
  intro M N n hn
  have lp : 0 < l := hp.out.pos
  have h : delta l B M N n ≤ 3*((W+1)*(2+M)*(N+1))*((B+1)*(2+M)*(N+1)*l^(2*N)) := by
    have e : n+1 ≤ (W+1)*(2+M)*(N+1) := by
      calc
        _ ≤ W*M*N+1 := Nat.succ_le_succ hn
        _ ≤ _ := by ring_nf; omega
    let d := (B+1)*(2+M)*(N+1)*l^(2*N)
    have f : cap l B M N ≤ d := by unfold cap d;gcongr;omega
    have g := Nat.mul_le_mul e f
    have p : 0 < (n+1)*cap l B M N := by unfold cap;positivity
    unfold delta
    rw [mul_assoc 3]
    change _ ≤ 3*(_*d)
    omega
  apply (log_le_log (by unfold delta;positivity) (Nat.cast_le.mpr h)).trans
  push_cast
  repeat rw [log_mul (by positivity) (by positivity)]
  rw [log_pow]
  push_cast
  have e : log (N+1 : ℝ) ≤ N := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<N+1 by positivity)]
  have g : log 2 ≤ log (2+(M:ℝ)) := log_le_log (by norm_num) (by simp)
  have p : 0 < log 2 := log_pos (by norm_num)
  have cp : 0 ≤ c := by
    unfold c
    exact add_nonneg (add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by simp))) (log_nonneg (by simp))
  have b : c ≤ c/log 2 * ((N:ℝ)+log (2+M)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α:=ℝ) N)]) cp
  have u := mul_nonneg (log_nonneg (show (1:ℝ) ≤ l by exact_mod_cast lp)) (p.le.trans g)
  unfold c at *
  nlinarith
end II179
