import CandidateI.TwoForms

/-!
# Examples of Remark `twobases` (one equation in two bases)

* `twobases_zero`, `twobases_Q_ne_zero`, `twobases_rational`: for `b = 2`,
  `b' = 4` and `Q = Y² - Y'` the polynomial `Q` is nonzero, the operator
  `Q(V₂, V₄)` is zero, so condition (iii) of Proposition `twoforms` would hold
  for every list if only `Q ≠ 0` were asked.
* `not_two_dilations`: `1 - V₂₀ - V₃₀ - V₄₅` is not a polynomial in two
  dilations `V_b`, `V_b'` (`b, b' ≥ 1`), as operators on power series. The
  printed argument goes through the indecomposable elements of a monoid; the
  proof here compares the coefficients at `z^20`, `z^30`, `z^45` of the images
  of `z` and uses the `5`-adic valuation (`not_three`).
* `twobases_product`: the multiplication identity
  `(1 - X^{ν(20)} - X^{ν(30)} - X^{ν(45)}) (1 - X^{ν(20)} - X^{ν(45)} + X^{ν(30)})
   = (1 - X^{ν(20)} - X^{ν(45)})² - X^{ν(20)} X^{ν(45)}` in `K[X_S]`, for any
  alphabet containing `2, 3, 5`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto Finset MvPolynomial
open scoped Classical

namespace CandidateI.Examples
noncomputable section

/-! ### `b = 2`, `b' = 4`, `Q = Y² - Y'` -/

theorem twobases_Q_ne_zero : (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
  intro h
  have := congrArg (eval ![(0 : K), 1]) h
  norm_num at this

theorem twobases_zero (f : Series) : TwoForms.twoOp 2 4 (X 0 ^ 2 - X 1) f = 0 := by
  have e : (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) K) =
      monomial (Finsupp.single 0 2) 1 + monomial (Finsupp.single 1 1) (-1) := by
    rw [X_pow_eq_monomial, sub_eq_add_neg, X, ← map_neg]
  rw [e, TwoForms.twoOp_add, TwoForms.twoOp_monomial, TwoForms.twoOp_monomial]
  simp

theorem twobases_rational (f : Series) : TwoForms.twoOp 2 4 (X 0 ^ 2 - X 1) f ∈ rational := by
  rw [twobases_zero]
  exact Submodule.zero_mem _

/-! ### `1 - V₂₀ - V₃₀ - V₄₅` is not a polynomial in two dilations -/

theorem five_split {b b' m n t : ℕ} (h : b ^ m * b' ^ n = t) (h5 : 5 ∣ t) (h25 : ¬ 25 ∣ t) :
    (m = 1 ∧ 5 ∣ b ∧ ¬ 5 ∣ b' ^ n) ∨ (n = 1 ∧ 5 ∣ b' ∧ ¬ 5 ∣ b ^ m) := by
  have p5 : Nat.Prime 5 := by norm_num
  have e : (5 : ℕ) ^ 2 = 25 := by norm_num
  subst h
  have one (c c' k k' : ℕ) (h25 : ¬ 25 ∣ c ^ k * c' ^ k') (h1 : 5 ∣ c ^ k) :
      k = 1 ∧ 5 ∣ c ∧ ¬ 5 ∣ c' ^ k' := by
    have h2 : ¬ 5 ∣ c' ^ k' := fun h2 => h25 (by
      have := Nat.mul_dvd_mul h1 h2
      rwa [show (5 : ℕ) * 5 = 25 by norm_num] at this)
    have hc := p5.dvd_of_dvd_pow h1
    refine ⟨?_, hc, h2⟩
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · rw [pow_zero] at h1
        exact absurd (Nat.le_of_dvd one_pos h1) (by norm_num)
      · rfl
    · exfalso
      apply h25
      have : 5 ^ 2 ∣ c ^ k := (pow_dvd_pow_of_dvd hc 2).trans (pow_dvd_pow c hk)
      rw [e] at this
      exact dvd_mul_of_dvd_left this _
  rcases (Nat.Prime.dvd_mul p5).mp h5 with h1 | h1
  · exact Or.inl (one b b' m n h25 h1)
  · exact Or.inr (one b' b n m (by rwa [mul_comm]) h1)

/-- One base divisible by `5`, the other not: impossible for `20` and `45`. -/
theorem one_side {b b' n₁ n₃ : ℕ} (hb : 5 ∣ b) (h1 : b * b' ^ n₁ = 20)
    (h3 : b * b' ^ n₃ = 45) : False := by
  have hg : b ∣ Nat.gcd 20 45 := Nat.dvd_gcd (Dvd.intro _ h1) (Dvd.intro _ h3)
  rw [show Nat.gcd 20 45 = 5 by norm_num] at hg
  have b5 : b = 5 := Nat.dvd_antisymm hg hb
  subst b5
  have e1 : b' ^ n₁ = 4 := by omega
  have e3 : b' ^ n₃ = 9 := by omega
  have hn1 : n₁ ≠ 0 := by rintro rfl; rw [pow_zero] at e1; omega
  have hn3 : n₃ ≠ 0 := by rintro rfl; rw [pow_zero] at e3; omega
  have d1 : b' ∣ 4 := e1 ▸ dvd_pow_self b' hn1
  have d3 : b' ∣ 9 := e3 ▸ dvd_pow_self b' hn3
  have hg' : b' ∣ Nat.gcd 4 9 := Nat.dvd_gcd d1 d3
  rw [show Nat.gcd 4 9 = 1 by norm_num, Nat.dvd_one] at hg'
  rw [hg', one_pow] at e1
  omega

/-- `20`, `30` and `45` do not lie together in a monoid `{b^m b'^n}`. -/
theorem not_three {b b' m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} (h1 : b ^ m₁ * b' ^ n₁ = 20)
    (h2 : b ^ m₂ * b' ^ n₂ = 30) (h3 : b ^ m₃ * b' ^ n₃ = 45) : False := by
  have s1 := five_split h1 (by norm_num) (by norm_num)
  have s2 := five_split h2 (by norm_num) (by norm_num)
  have s3 := five_split h3 (by norm_num) (by norm_num)
  by_cases hb : 5 ∣ b <;> by_cases hb' : 5 ∣ b'
  · -- both bases divisible by 5: each of 20, 30, 45 is `b` or `b'`
    have val {m n t : ℕ} (h : b ^ m * b' ^ n = t)
        (s : (m = 1 ∧ 5 ∣ b ∧ ¬ 5 ∣ b' ^ n) ∨ (n = 1 ∧ 5 ∣ b' ∧ ¬ 5 ∣ b ^ m)) :
        b = t ∨ b' = t := by
      rcases s with ⟨rfl, -, hn⟩ | ⟨rfl, -, hm⟩
      · have : n = 0 := by
          by_contra hn0
          exact hn (dvd_pow hb' hn0)
        subst this
        left; simpa using h
      · have : m = 0 := by
          by_contra hm0
          exact hm (dvd_pow hb hm0)
        subst this
        right; simpa using h
    rcases val h1 s1 with e1 | e1 <;> rcases val h2 s2 with e2 | e2 <;>
      rcases val h3 s3 with e3 | e3 <;> omega
  · have m1 : m₁ = 1 := by rcases s1 with ⟨h, -⟩ | ⟨-, h, -⟩; exacts [h, absurd h hb']
    have m3 : m₃ = 1 := by rcases s3 with ⟨h, -⟩ | ⟨-, h, -⟩; exacts [h, absurd h hb']
    subst m1 m3
    rw [pow_one] at h1 h3
    exact one_side hb h1 h3
  · have n1 : n₁ = 1 := by rcases s1 with ⟨-, h, -⟩ | ⟨h, -⟩; exacts [absurd h hb, h]
    have n3 : n₃ = 1 := by rcases s3 with ⟨-, h, -⟩ | ⟨h, -⟩; exacts [absurd h hb, h]
    subst n1 n3
    rw [pow_one, mul_comm] at h1 h3
    exact one_side hb' h1 h3
  · rcases s1 with ⟨-, h, -⟩ | ⟨-, h, -⟩
    exacts [hb h, hb' h]

theorem coeff_twoOp_X {b b' : ℕ} (hb : 0 < b) (hb' : 0 < b') (Q : MvPolynomial (Fin 2) K)
    (t : ℕ) :
    PowerSeries.coeff t (TwoForms.twoOp b b' Q PowerSeries.X) =
      ∑ c ∈ Q.support, if b ^ c 0 * b' ^ c 1 = t then Q.coeff c else 0 := by
  rw [TwoForms.twoOp, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hn : b ^ c 0 * b' ^ c 1 ≠ 0 := by positivity
  rw [PowerSeries.coeff_smul, VX hn, Polynomial.coe_pow, Polynomial.coe_X,
    PowerSeries.coeff_X_pow]
  by_cases h : b ^ c 0 * b' ^ c 1 = t
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Remark `twobases`**: `1 - V₂₀ - V₃₀ - V₄₅` is not a polynomial in two
dilations `V_b`, `V_b'` with `b, b' ≥ 1`. -/
theorem not_two_dilations {b b' : ℕ} (hb : 0 < b) (hb' : 0 < b') (Q : MvPolynomial (Fin 2) K) :
    ¬ ∀ f : Series, TwoForms.twoOp b b' Q f = f - V 20 f - V 30 f - V 45 f := by
  intro h
  have hX := h PowerSeries.X
  have hit (t : ℕ) (t1 : t ≠ 1) (ht : t = 20 ∨ t = 30 ∨ t = 45) :
      ∃ c ∈ Q.support, b ^ c 0 * b' ^ c 1 = t := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    have e := congrArg (PowerSeries.coeff t) hX
    rw [coeff_twoOp_X hb hb' Q t, Finset.sum_eq_zero fun c hc => by simp [hne c hc]] at e
    rw [VX (by norm_num : (20 : ℕ) ≠ 0), VX (by norm_num : (30 : ℕ) ≠ 0),
      VX (by norm_num : (45 : ℕ) ≠ 0)] at e
    simp only [Polynomial.coe_pow, Polynomial.coe_X, map_sub, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X, t1, ite_false] at e
    rcases ht with rfl | rfl | rfl <;> norm_num at e
  obtain ⟨c₁, -, e₁⟩ := hit 20 (by norm_num) (Or.inl rfl)
  obtain ⟨c₂, -, e₂⟩ := hit 30 (by norm_num) (Or.inr (Or.inl rfl))
  obtain ⟨c₃, -, e₃⟩ := hit 45 (by norm_num) (Or.inr (Or.inr rfl))
  exact not_three e₁ e₂ e₃

/-! ### The multiplication identity -/

/-- **Remark `twobases`**: multiplication of `1 - V₂₀ - V₃₀ - V₄₅` by
`1 - V₂₀ - V₄₅ + V₃₀` gives `(1 - V₂₀ - V₄₅)² - V₂₀ V₄₅`, in `K[X_S]` for any
alphabet with exponents `a₂₀, a₃₀, a₄₅` of `20, 30, 45`. -/
theorem twobases_product {S : Alphabet} (hs : PrimeSet S) (a₂₀ a₃₀ a₄₅ : Expn S)
    (h₂₀ : index S a₂₀ = 20) (h₃₀ : index S a₃₀ = 30) (h₄₅ : index S a₄₅ = 45) :
    (1 - monomial a₂₀ (1 : K) - monomial a₃₀ 1 - monomial a₄₅ 1) *
        (1 - monomial a₂₀ 1 - monomial a₄₅ 1 + monomial a₃₀ 1) =
      (1 - monomial a₂₀ 1 - monomial a₄₅ 1) ^ 2 - monomial a₂₀ 1 * monomial a₄₅ 1 := by
  have sq : (monomial a₃₀ (1 : K)) ^ 2 = monomial a₂₀ 1 * monomial a₄₅ 1 := by
    rw [pow_two, monomial_mul_monomial, monomial_mul_monomial, one_mul]
    have e : a₃₀ + a₃₀ = a₂₀ + a₄₅ :=
      indexInj hs (by rw [indexAdd, indexAdd, h₂₀, h₃₀, h₄₅])
    rw [e]
  linear_combination (-1 : MvPolynomial S K) * sq

end
end CandidateI.Examples
