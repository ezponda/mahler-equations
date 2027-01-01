import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Order.OrderClosed

namespace Common
open Real Filter
theorem words {q p L : ℕ} (hp : p ∣ q) (w : List ℕ)
    (letters : ∀ r ∈ w, q ∣ r ∧ r ≤ L) :
    p^w.length ∣ w.prod ∧ w.prod ≤ L^w.length := by
  induction w with
  | nil => simp
  | cons r w ih =>
    obtain ⟨d,h⟩ := letters r (by simp)
    obtain ⟨a,b⟩ := ih (fun s hs => letters s (by simp [hs]))
    simp only [List.length_cons,List.prod_cons,pow_succ']
    exact ⟨Nat.mul_dvd_mul (hp.trans d) a,Nat.mul_le_mul h b⟩

theorem share {p L s k e : ℕ} (hp : 1 < p) (hl : p ≤ L)
    (hs : 1 < s) (hk : k ≤ e) (hw : s ≤ L^k) :
    log p / log L ≤ (e:ℝ) * log p / log s := by
  have P := log_pos (show (1:ℝ) < p by exact_mod_cast hp)
  have D := log_pos (show (1:ℝ) < L by exact_mod_cast hp.trans_le hl)
  have J : (1:ℝ) < s := by exact_mod_cast hs
  have B := log_le_log (by linarith : (0:ℝ) < s) (show (s:ℝ) ≤ (L:ℝ)^k by exact_mod_cast hw)
  rw [log_pow] at B
  rw [div_le_div_iff₀ D (log_pos J)]
  have N : (k:ℝ) ≤ e := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_left (B.trans (mul_le_mul_of_nonneg_right N D.le)) P.le]
end Common
