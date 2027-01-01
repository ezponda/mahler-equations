import ArticleOne.I4DispersaNumerical
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open Real
variable {m δ L U : ℝ} {C p d b s : ℕ}

theorem gapRate (hm : 1 ≤ m) (hδ : 0 ≤ δ)
    (small : δ*((C : ℝ)+1) ≤ 1/5)
    (prime : (p : ℝ) ≤ m^(δ/8))
    (scale : m^(9/20 : ℝ) ≤ L) :
    m^(1/5 : ℝ)*(m^δ*p)^(C+1) ≤ L := by
  have pos : 0 < m := by linarith
  calc
    _ ≤ m^(1/5 : ℝ)*(m^δ*m^(δ/8))^(C+1) := by gcongr
    _ = m^((1/5 : ℝ)+(δ+δ/8)*((C : ℝ)+1)) := by
      rw [← Real.rpow_add pos,← Real.rpow_mul_natCast pos.le,← Real.rpow_add pos,Nat.cast_add,Nat.cast_one]
    _ ≤ _ := le_trans (Real.rpow_le_rpow_of_exponent_le hm (by linarith)) scale

theorem savingBound {x : ℝ} (hx : 1 ≤ x) (dd : (d : ℝ) ≤ x) :
    (saving d : ℝ) ≤ 7*x^2 := by
  unfold saving
  push_cast
  nlinarith [mul_self_le_mul_self (Nat.cast_nonneg d (α := ℝ)) dd]

theorem lengthRate {M : ℝ} (hm : 1 ≤ m) (hδ : 0 ≤ δ)
    (hl : 0 < L) (hM : 0 ≤ M) (sm : 14*s*M ≤ m^(δ/8))
    (db : (b : ℝ) ≤ m^(δ/8)) (dd : (d : ℝ) ≤ m^(δ/8))
    (windowSize : L ≤ 2*(L-U)*m^(δ/2)) :
    L*(saving d*((s : ℝ)*b*M)) ≤ (L-U)*m^δ := by
  let x := m^(δ/8)
  have pos : 0 < m := by linarith
  have hx : 1 ≤ x := Real.one_le_rpow hm (by positivity)
  have cost : 2*(saving d*((s : ℝ)*b*M)) ≤ x^4 := by
    calc
      _ ≤ 2*((7*x^2)*(s*x*M)) := by
        gcongr
        exact savingBound hx dd
      _ = (14*s*M)*x^3 := by ring
      _ ≤ x*x^3 := mul_le_mul_of_nonneg_right sm (by positivity)
      _ = _ := by ring
  have eq : x^4 = m^(δ/2) := by
    unfold x
    rw [← Real.rpow_mul_natCast pos.le]
    congr 1
    norm_num
    ring
  rw [eq] at cost
  have le := mul_le_mul_of_nonneg_right windowSize (Real.rpow_pos_of_pos pos (δ/2)).le
  have e : m^δ = m^(δ/2)*m^(δ/2) := by rw [← Real.rpow_add pos]; ring_nf
  rw [e]
  nlinarith only [le,mul_le_mul_of_nonneg_left cost hl.le]
theorem windowRate {h : ℝ} (hm : 1 ≤ m) (hl : L ≤ 2*m^(1/2 : ℝ))
    (l : L = h + m^(1/2-δ/2)) (u : U = h - m^(1/10 : ℝ)) :
    L ≤ 2*(L-U)*m^(δ/2) := by
  have pos : 0 < m := by linarith
  have e : m^(1/2 : ℝ) = m^(1/2-δ/2)*m^(δ/2) := by rw [← Real.rpow_add pos]; ring_nf
  have step : 2*m^(1/2-δ/2) ≤ 2*(L-U) := by
    linarith [Real.rpow_pos_of_pos pos (1/10 : ℝ)]
  apply hl.trans
  rw [e,← mul_assoc]
  exact mul_le_mul_of_nonneg_right step (by positivity)

theorem widthsRate (hm : 1 ≤ m) (h : 2 ≤ m^(1/10 : ℝ))
    (starBound : star C L ≤ m^(1/10 : ℝ)) :
    m^(1/10 : ℝ)+star C L ≤ m^(1/5 : ℝ) ∧ 2*star C L ≤ m^(1/5 : ℝ) := by
  have pos : 0 < m := by linarith
  have e : m^(1/5 : ℝ) = m^(1/10 : ℝ)*m^(1/10 : ℝ) := by
    rw [← Real.rpow_add pos]; norm_num
  rw [e]
  constructor <;> nlinarith
end I4Dispersa
