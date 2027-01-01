import ArticleOne.I4DescensoBand
namespace I4Descenso
open Real MvPolynomial
noncomputable section
variable {J V T : Type*} [Fintype T]

/-- At each band the upper endpoint controls every centre, while
the lower endpoint controls every exit. No choice of row is frozen. -/
theorem bandTarget (P : MvPolynomial J ℤ) (top : MvPolynomial J ℚ)
    (val : V → MvPolynomial J ℤ → ℝ) (height : MvPolynomial J ℤ → ℝ)
    (rate : V → ℝ) (C ε₀ : ℝ)
    (seed : T → Seed) (I : T → Type*) [∀ t, Fintype (I t)]
    (col : ∀ t, I t → J) (c : ∀ t, ℕ → I t → ℚ)
    (band : ℕ → Prop) (active : ∃ t i, pderiv (col t i) top ≠ 0)
    (rank : ∀ t, Submodule.span ℚ (c t '' {q | band q}) = ⊤)
    (η ρ lo hi K ε B L : ℝ) (j : ℕ) (entry : ℕ → ℕ)
    (he : 0 ≤ η) (hr : 0 ≤ 1+ρ) (hk : 0 ≤ K) (hp : 0 ≤ ε)
    (bounds : ∀ q, band q → lo ≤ log q ∧ log q ≤ hi)
    (room : 4*exp ((1+ρ)*hi) ≤ entry j)
    (space : 2*(entry (j+1):ℝ)+1 ≤ exp (η*lo))
    (loss : K*hi ≤ L) (absorb : max L (B+j*L) ≤ ε*(exp (η*lo)-1))
    (detect : ∀ t q, band q →
      (∀ s i, pderiv (col s i) top ≠ 0 → (seed s).priority ≤ (seed t).priority) →
      ∑ i, c t q i • pderiv (col t i) top ≠ 0 →
      ∃ a : Target P val height rate C ε₀,
        (a.x:ℝ) ≤ 2*exp ((1+ρ)*log q) ∧ a.w = ⌊exp (η*log q)⌋₊ ∧ a.L ≤ K*log q) :
    ∃ a : Target P val height rate C ε₀, 2*a.x ≤ entry j ∧
        2*entry (j+1) ≤ a.w ∧ a.L ≤ L ∧ L ≤ ε*a.w ∧ B+j*L ≤ ε*a.w := by
  obtain ⟨t,q,hq,hm,hn⟩ := chooseRow seed I col c top band active rank
  obtain ⟨a,hx,hw,hL⟩ := detect t q hq hm hn
  obtain ⟨l,u⟩ := bounds q hq
  have lower : exp (η*lo)-1 ≤ a.w := by
    rw [hw]
    linarith [exp_le_exp.mpr (mul_le_mul_of_nonneg_left l he), Nat.lt_floor_add_one (exp (η*log q))]
  have h := absorb.trans (mul_le_mul_of_nonneg_left lower hp)
  refine ⟨a,?_,?_,hL.trans ((mul_le_mul_of_nonneg_left u hk).trans loss),
    (le_max_left _ _).trans h,(le_max_right _ _).trans h⟩
  · have z : 2*(a.x:ℝ) ≤ entry j := by
      linarith [exp_le_exp.mpr (mul_le_mul_of_nonneg_left u hr)]
    exact_mod_cast z
  · exact_mod_cast (show 2*(entry (j+1):ℝ) ≤ a.w by linarith)

/-- R = 4/η. The spare unit absorbs rounding down of the window
and rounding up of the next entry. -/
theorem nextBand {η ρ lo hi : ℝ} (recurrence : η*lo = 4*hi)
    (rho : ρ ≤ 1) (large : 2 ≤ hi) :
    2*(⌈4*exp ((1+ρ)*hi)⌉₊ : ℝ)+1 ≤ exp (η*lo) := by
  have h : 11 ≤ exp (2*hi) := by
    have e := add_one_le_exp (hi/2)
    have h2 : (2:ℝ) ≤ exp (hi/2) := by linarith
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 4
    rw [← exp_nat_mul] at pow
    norm_num at pow
    convert le_trans (by norm_num : (11:ℝ) ≤ 16) pow using 2
    ring
  have cmp := exp_le_exp.mpr (show (1+ρ)*hi ≤ 2*hi by nlinarith)
  rw [recurrence, show 4*hi = 2*hi + 2*hi by ring, exp_add]
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 4*exp ((1+ρ)*hi) by positivity)
  nlinarith

/-- scalarcells. The lower bound is only needed at a place where
the smaller polynomial is nonzero. No recurrence or band hypothesis. -/
theorem scalar {R : Type*} (deg : R → ℕ) (nz : R → Prop) (val : V → R → ℝ)
    (rate : V → ℝ) (r : ℝ) (cost : R → ℝ) (decay : ∀ v, r ≤ rate v)
    (lower : ∀ p, nz p → ∀ v, val v p ≠ 0 → exp (-cost p) ≤ val v p)
    (step : ∀ p, nz p → (∀ v, val v p = 0) →
      ∃ q w, nz q ∧ deg q < deg p ∧ cost q < r * w / 2 ∧
        0 ≤ w ∧ ∀ v, val v q ≤ exp (-rate v * (w/2))) :
    ∀ p, nz p → ¬ ∀ v, val v p = 0 := by
  intro p
  induction n : deg p using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro h van
    obtain ⟨q,w,hq,d,loss,hw,small⟩ := step p h van
    apply ih (deg q) (by omega) q rfl hq
    intro v
    by_contra ne
    have := exp_le_exp.mp ((lower q hq v ne).trans (small v))
    nlinarith [mul_le_mul_of_nonneg_right (decay v) hw]
end
end I4Descenso
