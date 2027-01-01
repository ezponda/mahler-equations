import BandStatements

/-! One-sided exponent separation for comparable smooth band indices. -/
namespace ArticleI.Manuscript
open Finset Filter
open scoped Classical

theorem windowLogIndex (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ) :
    Real.log (index S a) = ∑ p : S, Real.log p.val * a p := by
  unfold index
  rw [Nat.cast_prod,Real.log_prod]
  · apply sum_congr rfl
    intro p _
    rw [Nat.cast_pow,Real.log_pow,mul_comm]
  · intro p _
    exact_mod_cast pow_ne_zero (a p) (hs p p.property).ne_zero

/-- Two separated rows at comparable band sizes differ by a logarithmic
margin in either prescribed direction. The constant and threshold are
uniform over the rows, including those with zero coordinates. -/
theorem windowOrderedExponentGap (S : Alphabet) (hs : PrimeSet S) (C η : ℝ)
    (hC : 1 < C) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℝ in atTop, ∀ (a b : S →₀ ℕ),
      L ≤ (index S a : ℝ) → (index S b : ℝ) ≤ C*L →
      η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) - (fun p : S => (b p : ℝ)/Real.log L)‖ →
      ∃ p : S, ε * Real.log L ≤ (a p : ℝ) - (b p : ℝ) := by
  let W : ℝ := ∑ p : S, Real.log p.val
  have wp (p : S) : Real.log 2 ≤ Real.log p.val :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (hs p p.property).two_le)
  have pl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w0 : 0 ≤ W := sum_nonneg (fun p _ => pl.le.trans (wp p))
  let ε := η * Real.log 2 / (2*(W+Real.log 2))
  have ep : 0 < ε := div_pos (mul_pos hη pl) (by positivity)
  have eη : ε ≤ η := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have eW : ε*W ≤ η*Real.log 2/2 := by
    have e : ε*(2*(W+Real.log 2)) = η*Real.log 2 := by
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨ε,ep,?_⟩
  have rate : 0 < η*Real.log 2/2 := by positivity
  have grow := (Real.tendsto_log_atTop.eventually_gt_atTop (Real.log C/(η*Real.log 2/2)))
  filter_upwards [grow,eventually_gt_atTop (1:ℝ)] with L growth large
  let T := Real.log L
  have tp : 0 < T := Real.log_pos large
  have budget : Real.log C < (η*Real.log 2/2)*T :=
    mul_comm T _ ▸ (div_lt_iff₀ rate).mp growth
  intro a b lower upper sep
  by_contra no
  push Not at no
  obtain ⟨p,hp⟩ : ∃ p : S, η ≤ |(a p : ℝ)/T - (b p : ℝ)/T| := by
    by_contra nope
    push Not at nope
    exact sep.not_gt ((pi_norm_lt_iff hη).mpr (fun p => by
      simpa only [Pi.sub_apply,Real.norm_eq_abs,T] using nope p))
  rw [← sub_div,abs_div,abs_of_pos tp,le_div_iff₀ tp] at hp
  have direction : (a p : ℝ) - (b p : ℝ) ≤ -η*T := by
    rcases le_abs.mp hp with h|h
    · exact (False.elim ((no p).not_ge ((mul_le_mul_of_nonneg_right eη tp.le).trans h)))
    · linarith
  let d (q : S) : ℝ := (a q : ℝ)-(b q : ℝ)
  let w (q : S) : ℝ := Real.log q.val
  have diff : (∑ q : S, w q*d q) = Real.log (index S a) - Real.log (index S b) := by
    simp only [windowLogIndex S hs,w,d,mul_sub,sum_sub_distrib]
  have logA : Real.log L ≤ Real.log (index S a) := Real.log_le_log (by positivity) lower
  have logB : Real.log (index S b) ≤ Real.log C + Real.log L := by
    rw [← Real.log_mul (by positivity : C ≠ 0) (by positivity : L ≠ 0)]
    exact Real.log_le_log (by exact_mod_cast indexPos hs b) upper
  have de : w p*d p ≤ -(η*Real.log 2*T) := by
    calc
      _ ≤ w p*(-η*T) := mul_le_mul_of_nonneg_left direction (pl.le.trans (wp p))
      _ ≤ _ := by
        have h := mul_le_mul_of_nonpos_right (wp p) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) tp.le)
        nlinarith
  have others : ∑ q ∈ (univ : Finset S).erase p, w q*d q ≤ ε*T*W := by
    calc
      _ ≤ ∑ q ∈ (univ : Finset S).erase p, w q*(ε*T) :=
        sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (no q).le (pl.le.trans (wp q)))
      _ = ε*T*(∑ q ∈ (univ : Finset S).erase p, w q) := by
        rw [← sum_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun q _ _ => pl.le.trans (wp q)))
        (mul_nonneg ep.le tp.le)
  rw [← sum_erase_add univ (fun q => w q*d q) (mem_univ p)] at diff
  have er := mul_le_mul_of_nonneg_right eW tp.le
  nlinarith

end ArticleI.Manuscript
