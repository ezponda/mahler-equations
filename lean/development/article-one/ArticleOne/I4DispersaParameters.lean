import ArticleOne.I4DispersaRates
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real
variable {S : Alphabet} {U L m M δ : ℝ} {p H b d C : ℕ}

set_option maxHeartbeats 600000 in
theorem parameters (hs : PrimeSet S) (hp : p.Prime) (lt : d < p) (hh : 0 < H)
    (hm : 1 ≤ m) (hδ : 0 ≤ δ) (small : δ*((C : ℝ)+1) ≤ 1/5)
    (hM : 0 ≤ M) (mp : ∀ i, Real.log (primes S i) ≤ M)
    (sm : 14*S.card*M ≤ m^(δ/8)) (large : 16 ≤ m^(δ/8))
    (db : (b : ℝ) ≤ m^(δ/8)) (prime : (p : ℝ) ≤ m^(δ/8))
    (scale : m^(9/20 : ℝ) ≤ L) (upper : L ≤ 2*m^(1/2 : ℝ))
    (u : U = log H-m^(1/10 : ℝ)) (l : L = log H + m^(1/2-δ/2))
    (half : L ≤ 2*U) (starBound : star C L ≤ m^(1/10 : ℝ)) :
    ∃ n : ℕ, ∃ s : Numerical S p n H b d U L,
      s.A = L^C ∧ s.T = L/(↑(p^n : ℕ) : ℝ) ∧ s.δ = 1/s.T^C ∧ s.D = star C L ∧
      (↑(p^n : ℕ) : ℝ)*m^δ ≤ L ∧ L < (↑(p^n : ℕ) : ℝ)*(m^δ*p) := by
  let x := m^(δ/8)
  have x16 : 16 ≤ x := large
  have pos : 0 < m := by linarith
  have delta : δ ≤ 1/5 := by nlinarith [Nat.cast_nonneg C (α := ℝ)]
  have pow (a : ℕ) : x^a = m^((δ/8)*a) := (Real.rpow_mul_natCast pos.le _ _).symm
  have eq : x^8 = m^δ := by rw [pow]; norm_num
  have ten : x^10 ≤ L := by
    rw [pow]
    apply le_trans _ scale
    apply Real.rpow_le_rpow_of_exponent_le hm
    norm_num
    linarith
  have mono {i j : ℕ} (h : i ≤ j) : x^i ≤ x^j :=
    pow_le_pow_right₀ (by linarith) h
  have x2 : x^2 ≤ L := (mono (by decide : 2 ≤ 10)).trans ten
  have xl : x ≤ L := by nlinarith
  have hl : 1 ≤ L := by linarith
  have dl : (d : ℝ) ≤ x := le_trans (by exact_mod_cast lt.le) prime
  have wi : 2 ≤ m^(1/10 : ℝ) := le_trans (by linarith : (2:ℝ) ≤ x)
    (Real.rpow_le_rpow_of_exponent_le hm (by linarith))
  have wr := widthsRate hm wi starBound
  have topH : 4*(H : ℝ) ≤ exp L := by
    have grow : 2 ≤ m^(1/2-δ/2) := wi.trans (Real.rpow_le_rpow_of_exponent_le hm (by linarith))
    have four : (4:ℝ) ≤ exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      nlinarith
    rw [l,add_comm,exp_add,exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_right (four.trans (exp_le_exp.mpr grow)) (by positivity)
  have sep : 2*((d : ℝ)+1) ≤ L^6 := by
    apply le_trans _ (pow_le_pow_right₀ hl (by decide : 2 ≤ 6))
    nlinarith
  have topD : 8*(d : ℝ) ≤ exp (star C L) := by
    have a := separationCost (C := C) (d := 4*d) hl (by
      push_cast
      apply le_trans _ (pow_le_pow_right₀ hl (by decide : 2 ≤ 6))
      nlinarith)
    push_cast at a
    unfold star
    nlinarith [one_le_pow₀ (n := C) hl,Nat.cast_nonneg d (α := ℝ)]
  refine numerical hs hp lt hh hM mp hl (Real.rpow_pos_of_pos pos δ)
    (by rw [← eq]; exact (mono (by decide : 8 ≤ 10)).trans ten) ?_ ?_ ?_
    (lengthRate hm hδ (by linarith) hM sm db dl (windowRate hm upper l u))
    (gapRate hm hδ small prime scale) (by linarith [wr.1]) wr.2 sep topH topD
    (starBound.trans ((Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (1/10:ℝ) ≤ 9/20)).trans scale))
  · rw [← eq]
    calc
      _ ≤ x*(x^8*x) := by gcongr
      _ = x^10 := by ring
      _ ≤ _ := ten
  · have aux : 14*((S.card : ℝ)*b*M) ≤ x^2 := by
      change 14*(S.card : ℝ)*M ≤ x at sm
      change (b : ℝ) ≤ x at db
      nlinarith only [mul_le_mul_of_nonneg_right sm (Nat.cast_nonneg b (α := ℝ)),
        mul_le_mul_of_nonneg_left db (show 0 ≤ x by linarith)]
    linarith
  · rw [← eq]
    change 14*(S.card : ℝ)*M ≤ x at sm
    have aux : 2*((S.card : ℝ)*M) ≤ x^8 := by nlinarith [mono (by decide : 1 ≤ 8)]
    nlinarith [mul_le_mul_of_nonneg_right aux (show 0 ≤ L by linarith),
      mul_le_mul_of_nonneg_right half (show 0 ≤ x^8 by positivity)]
end I4Dispersa
