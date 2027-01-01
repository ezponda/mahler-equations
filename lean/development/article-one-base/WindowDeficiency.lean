import WindowOrderedGaps
import WindowNearBoxes

/-! Quantitative deficiency of small boxes and foreign near boxes. -/
namespace ArticleI.Manuscript
open Finset Filter
open scoped Classical

/-- On one common tail, a foreign near box misses some coordinate of the
target by more than any fixed carry and conductor allowance. Padding
may vary with the scale and the prime. -/
theorem windowForeignNearDeficient (S : Alphabet) (hs : PrimeSet S) (C η : ℝ)
    (hC : 1 < C) (hη : 0 < η) :
    ∃ σ > (0:ℝ), ∀ K : ℕ, ∀ᶠ L : ℝ in atTop, ∀ (a b : S →₀ ℕ),
      L ≤ (index S a : ℝ) → (index S b : ℝ) ≤ C*L →
      η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) - (fun p : S => (b p : ℝ)/Real.log L)‖ →
      ∀ (r : S) (pad : S → ℕ), (∀ p : S, (pad p : ℝ) ≤ σ*Real.log L+1) →
      ∃ p : S, (nearWindowBox S b r pad).factorization p.val+K < a p := by
  obtain ⟨ε,ep,gap⟩ := windowOrderedExponentGap S hs C η hC hη
  refine ⟨ε/2,by positivity,?_⟩
  intro K
  have grow := Real.tendsto_log_atTop.eventually_gt_atTop (((K:ℝ)+1)/(ε/2))
  filter_upwards [grow,gap] with L lg logGap
  intro a b low hi sep r pad padCap
  obtain ⟨p,hp⟩ := logGap a b low hi sep
  have budget := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp lg
  have vals : (nearWindowBox S b r pad).factorization p.val ≤ b p+pad p := by
    rw [nearWindowBox_factorization S hs b r p pad]
    split <;> omega
  have vals' : ((nearWindowBox S b r pad).factorization p.val : ℝ) ≤ (b p : ℝ)+(pad p : ℝ) := by
    exact_mod_cast vals
  refine ⟨p,?_⟩
  have ht := padCap p
  have result : ((nearWindowBox S b r pad).factorization p.val : ℝ) + K < (a p : ℝ) := by
    linarith
  exact_mod_cast result

/-- A smooth box of strictly smaller exponent than the band has one
deficient coordinate after bounded losses. This does not rely on
separation between targets. -/
theorem windowSmallBoxDeficient (S : Alphabet) (hs : PrimeSet S) (δ C : ℝ)
    (δp : 0 < δ) (Cp : 0 < C) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (a b : S →₀ ℕ), L ≤ (index S a : ℝ) →
      (index S b : ℝ) ≤ C * L^(1-δ) →
      ∃ p : S, (index S b).factorization p.val+K < a p := by
  let W : ℝ := ∑ p : S, Real.log p.val
  have grow := Real.tendsto_log_atTop.eventually_gt_atTop ((Real.log C+(K:ℝ)*W)/δ)
  filter_upwards [grow,eventually_gt_atTop (1:ℝ)] with L growth large
  intro a b lower upper
  have Lp : 0 < L := zero_lt_one.trans large
  have budget := (div_lt_iff₀ δp).mp growth
  have al : Real.log L ≤ Real.log (index S a) := Real.log_le_log Lp lower
  have bu : Real.log (index S b) ≤ Real.log C+(1-δ)*Real.log L := by
    rw [← Real.log_rpow Lp,← Real.log_mul Cp.ne' (Real.rpow_pos_of_pos Lp _).ne']
    exact Real.log_le_log (by exact_mod_cast indexPos hs b) upper
  by_contra no
  push Not at no
  have smooth : Real.log (index S a) ≤ Real.log (index S b)+(K:ℝ)*W := by
    simp only [windowLogIndex S hs]
    calc
      _ ≤ ∑ p : S, Real.log p.val*((b p : ℝ)+(K:ℝ)) := by
        apply sum_le_sum
        intro p _
        have n := no p
        rw [indexFactor hs] at n
        apply mul_le_mul_of_nonneg_left (by exact_mod_cast n)
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt (hs p p.property).pos)
      _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,W,mul_comm (K:ℝ)]
  linarith

end ArticleI.Manuscript
