import CandidateI.Opening.Pascal
import CandidateI.LambertForm

/-!
# Counting divisors: the series `T_S` of the introduction of Article I

Section 1, paragraphs "Divisors" and "The numerator also matters" (labels `opening`, `smoothlambert`).
`T_S(z) = ∑_{d ∈ M_S} z^d/(1 - z^d) = ∑_{n ≥ 1} (∏_{p ∣ n, p ∈ S} (1 + ν_p(n))) z^n`.

* `opening_divisors`: the coefficients of `T_S`, for any set `S` of primes, the Lambert sum coefficient by coefficient, and, for
  finite `S`, the Lambert sum on the open unit disc.
* `opening_divisors_operator`: `∏_{p ∈ S} (1 - V_p) T_S = z/(1 - z)` for finite `S`, and the case `S = {2, 3}`.
* `opening_numerator_identity`, `opening_numerator`: the two fractions with denominator `(1 - X)(1 - Y)`, their supports, and the
  two series `T_{2,3}` and `T_2 + T_3`.

No external input.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial

noncomputable section
namespace CandidateI.Opening

/-! ## The coefficients -/

open scoped Classical in
/-- `T_S`: the coefficient of `z^n` is the number of divisors of `n` in `M_S`, the positive integers with all prime
divisors in `S`. -/
def divisorSeries (S : Set ℕ) : Series :=
  PowerSeries.mk fun n => ((n.divisors.filter fun d => ∀ p, p.Prime → p ∣ d → p ∈ S).card : K)

open scoped Classical in
theorem coeff_divisorSeries (S : Set ℕ) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (divisorSeries S) =
      ∏ p ∈ n.primeFactors.filter (· ∈ S), (1 + (n.factorization p : K)) := by
  have e : (n.divisors.filter fun d => ∀ p, p.Prime → p ∣ d → p ∈ S) =
      n.divisors.filter (· ∈ Nat.factoredNumbers (n.primeFactors.filter (· ∈ S))) := by
    refine Finset.filter_congr fun d hd => ?_
    have dn := Nat.dvd_of_mem_divisors hd
    have d0 : d ≠ 0 := fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ dn))
    rw [Nat.mem_factoredNumbers]
    constructor
    · intro h
      refine ⟨d0, fun p hp => ?_⟩
      have pp := Nat.prime_of_mem_primeFactorsList hp
      have pd := Nat.dvd_of_mem_primeFactorsList hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp, pd.trans dn, hn⟩, h p pp pd⟩
    · rintro ⟨-, h⟩ p pp pd
      exact (Finset.mem_filter.mp (h p ((Nat.mem_primeFactorsList d0).mpr ⟨pp, pd⟩))).2
  rw [divisorSeries, PowerSeries.coeff_mk, e, LambertForm.card_smooth_divisors _ hn]
  push_cast
  rfl

/-- For a finite set `S` of primes the product may be taken over `S`. -/
theorem coeff_divisorSeries_finset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    PowerSeries.coeff n (divisorSeries (S : Set ℕ)) =
      if n = 0 then 0 else ∏ p ∈ S, (1 + (n.factorization p : K)) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Set ℕ, T = S := ⟨_, rfl⟩
  have mem (p : ℕ) : p ∈ T ↔ p ∈ S := by rw [hT]; exact Finset.mem_coe
  rw [← hT]
  split_ifs with h
  · rw [h, divisorSeries, PowerSeries.coeff_mk, Nat.divisors_zero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero]
  · rw [coeff_divisorSeries _ h]
    refine Finset.prod_subset_one_on_sdiff (fun p hp => (mem p).mp (Finset.mem_filter.mp hp).2) ?_
      fun _ _ => rfl
    intro p hp
    obtain ⟨pS, no⟩ := Finset.mem_sdiff.mp hp
    have : ¬ p ∣ n := fun d =>
      no (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hS p pS, d, h⟩, (mem p).mpr pS⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd this, Nat.cast_zero, add_zero]

/-- The coefficients of `z^d/(1 - z^d)`. -/
theorem coeff_lambert {d : ℕ} (hd : 0 < d) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X : Series) ^ d * (1 - PowerSeries.X ^ d)⁻¹) =
      if n ≠ 0 ∧ d ∣ n then 1 else 0 := by
  have unit : PowerSeries.constantCoeff (1 - PowerSeries.X ^ d : Series) ≠ 0 := by
    simp [hd.ne']
  have e : (PowerSeries.X : Series) ^ d * (1 - PowerSeries.X ^ d)⁻¹ =
      PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then (1 : K) else 0 := by
    symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq unit]
    ext1 m
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_X_pow]
    simp only [PowerSeries.coeff_mk]
    by_cases le : d ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
      have h1 : d ∣ d + k ↔ d ∣ k := Nat.dvd_add_right (dvd_refl d)
      by_cases hk : k = 0
      · subst hk
        simp [hd.ne']
      · simp [hk, h1, le]
    · have ne : m ≠ d := by omega
      by_cases hm : m = 0
      · simp [hm, hd.ne]
      · have nd : ¬ d ∣ m := fun h => le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h)
        simp [ne, nd, le]
  rw [e, PowerSeries.coeff_mk]

open scoped Classical in
/-- **Article I, Section 1, "Divisors"**: the two formulas for `T_S`. For a set `S` of primes, `divisorSeries S` has the
coefficients `∏_{p ∣ n, p ∈ S} (1 + ν_p(n))`, which count the divisors of `n` in `M_S`; it is the Lambert sum
`∑_{d ∈ M_S} z^d/(1 - z^d)`, coefficient by coefficient (the terms with `d > N` do not change the coefficients up to `N`); and
for finite `S` the Lambert sum converges to it on the open unit disc. Uses: none.
Difference: convergence on the disc is stated for finite `S`; `S` need not consist of primes in the first two clauses. -/
theorem opening_divisors (S : Set ℕ) :
    (∀ n : ℕ, n ≠ 0 → PowerSeries.coeff n (divisorSeries S) =
        ∏ p ∈ n.primeFactors.filter (· ∈ S), (1 + (n.factorization p : K)) ∧
      PowerSeries.coeff n (divisorSeries S) =
        ((n.divisors.filter fun d => ∀ p, p.Prime → p ∣ d → p ∈ S).card : K)) ∧
    (∀ N n : ℕ, n ≤ N → PowerSeries.coeff n (divisorSeries S) =
      PowerSeries.coeff n (∑ d ∈ (Finset.Icc 1 N).filter fun d => ∀ p, p.Prime → p ∣ d → p ∈ S,
        (PowerSeries.X : Series) ^ d * (1 - PowerSeries.X ^ d)⁻¹)) ∧
    ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime) → S = F → ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun d : ℕ => if d ∈ Nat.factoredNumbers F then z ^ d / (1 - z ^ d) else 0)
        (∑' n, term (divisorSeries S) z n) := by
  refine ⟨fun n hn => ⟨coeff_divisorSeries S hn, PowerSeries.coeff_mk _ _⟩, fun N n le => ?_, ?_⟩
  · have step : ∀ d ∈ (Finset.Icc 1 N).filter fun d => ∀ p, p.Prime → p ∣ d → p ∈ S,
        PowerSeries.coeff n ((PowerSeries.X : Series) ^ d * (1 - PowerSeries.X ^ d)⁻¹) =
          if n ≠ 0 ∧ d ∣ n then 1 else 0 := fun d hd =>
      coeff_lambert (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1 n
    rw [map_sum, Finset.sum_congr rfl step, Finset.sum_boole, divisorSeries, PowerSeries.coeff_mk]
    congr 2
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨dn, n0⟩, h⟩
      have np := Nat.pos_of_ne_zero n0
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos dn np, (Nat.le_of_dvd np dn).trans le⟩, h⟩, n0, dn⟩
    · rintro ⟨⟨-, h⟩, n0, dn⟩
      exact ⟨⟨dn, n0⟩, h⟩
  · rintro F prime rfl z hz
    have h := LambertForm.hasSum_lambert F hz
    have e : SmoothLambert.TS F z = ∑' n, term (divisorSeries (F : Set ℕ)) z n := by
      rw [SmoothLambert.TS]
      refine tsum_congr fun n => ?_
      rw [term, coeff_divisorSeries_finset F prime n]
      split_ifs with h0
      · simp
      · simp [map_prod]
    rw [← e]
    exact h

/-! ## Removing the multiples of one prime at a time -/

/-- The series `z/(1 - z)`. -/
def unitSeries : Series := PowerSeries.mk fun n => if n = 0 then 0 else 1

theorem unitSeries_eq : unitSeries = PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹ := by
  have h := fun n => coeff_lambert one_pos n
  simp only [pow_one, one_dvd, and_true] at h
  ext1 n
  rw [h n, unitSeries, PowerSeries.coeff_mk]
  by_cases hn : n = 0 <;> simp [hn]

theorem divisorSeries_empty : divisorSeries ((∅ : Finset ℕ) : Set ℕ) = unitSeries := by
  ext1 n
  rw [coeff_divisorSeries_finset ∅ (by simp), unitSeries, PowerSeries.coeff_mk, Finset.prod_empty]

/-- `(1 - V_p) T_{S ∪ {p}} = T_S` for `p ∉ S`. -/
theorem remove_prime {p : ℕ} (hp : p.Prime) {A : Finset ℕ} (hA : ∀ q ∈ A, q.Prime) (no : p ∉ A) :
    divisorSeries (insert p A : Finset ℕ) - V p (divisorSeries (insert p A : Finset ℕ)) =
      divisorSeries (A : Set ℕ) := by
  have hi : ∀ q ∈ insert p A, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    exacts [hp, hA q hq]
  ext1 n
  rw [map_sub, coeff_V, coeff_divisorSeries_finset _ hi, coeff_divisorSeries_finset _ hi,
    coeff_divisorSeries_finset _ hA]
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn, ite_eq_right hn, Finset.prod_insert no, Finset.prod_insert no]
  by_cases d : p ∣ n
  · obtain ⟨m, rfl⟩ := d
    have m0 : m ≠ 0 := right_ne_zero_of_mul hn
    rw [ite_eq_left (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ hp.pos, ite_eq_right m0]
    have fp : (p * m).factorization p = m.factorization p + 1 := by
      rw [Nat.factorization_mul hp.ne_zero m0, Finsupp.add_apply, hp.factorization, Finsupp.single_eq_same,
        add_comm]
    have fq : ∏ q ∈ A, (1 + ((p * m).factorization q : K)) = ∏ q ∈ A, (1 + (m.factorization q : K)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have ne : q ≠ p := fun e => no (e ▸ hq)
      rw [Nat.factorization_mul hp.ne_zero m0, Finsupp.add_apply, hp.factorization,
        Finsupp.single_eq_of_ne ne, zero_add]
    rw [fp, fq]
    push_cast
    ring
  · rw [ite_eq_right d, Nat.factorization_eq_zero_of_not_dvd d, Nat.cast_zero]
    ring

open scoped Classical in
theorem remove_primes {S : Alphabet} (hS : PrimeSet S) (s : Finset S) :
    applyOp S (∏ p ∈ s, (1 - X p)) (divisorSeries (S : Set ℕ)) =
      divisorSeries ((S \ s.image Subtype.val : Finset ℕ) : Set ℕ) := by
  have zero (A : Finset ℕ) (hA : ∀ q ∈ A, q.Prime) :
      PowerSeries.constantCoeff (divisorSeries (A : Set ℕ)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_divisorSeries_finset A hA, ite_eq_left rfl]
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, opOne, Finset.image_empty, Finset.sdiff_empty]
  | insert p s hp ih =>
    have split : S \ s.image Subtype.val = insert p.val (S \ (insert p s).image Subtype.val) := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.image_insert, not_or]
      constructor
      · rintro ⟨a, b⟩
        by_cases e : q = p.val
        · exact Or.inl e
        · exact Or.inr ⟨a, e, b⟩
      · rintro (rfl | ⟨a, -, b⟩)
        · refine ⟨p.2, fun h => hp ?_⟩
          obtain ⟨r, hr, e⟩ := Finset.mem_image.mp h
          exact Subtype.ext e ▸ hr
        · exact ⟨a, b⟩
    rw [Finset.prod_insert hp, opMul hS _ _ (zero S hS), ih, opSub, opOne, opVar, split]
    refine remove_prime (hS p p.2) (fun q hq => hS q (Finset.mem_sdiff.mp hq).1) ?_
    simp

/-- **Article I, Section 1, "Divisors"**: `∏_{p ∈ S} (1 - V_p) T_S = z/(1 - z)` for a finite set `S` of primes, and for
`S = {2, 3}` the identity `T(z) - T(z²) - T(z³) + T(z⁶) = z/(1 - z)`. Uses: none. Difference: none. -/
theorem opening_divisors_operator :
    (∀ S : Alphabet, PrimeSet S → applyOp S (∏ p : S, (1 - X p)) (divisorSeries (S : Set ℕ)) =
      PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹) ∧
    let T := divisorSeries (({2, 3} : Finset ℕ) : Set ℕ)
    T - V 2 T - V 3 T + V 6 T = PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹ := by
  classical
  constructor
  · intro S hS
    rw [remove_primes hS, ← unitSeries_eq, ← divisorSeries_empty]
    congr 2
    ext q
    simp
  · intro T
    have two : ∀ q ∈ ({3} : Finset ℕ), q.Prime := fun q hq => by
      rw [Finset.mem_singleton.mp hq]
      exact Nat.prime_three
    have a := remove_prime Nat.prime_two two (by decide)
    have b := remove_prime Nat.prime_three (A := ∅) (by simp) (by simp)
    rw [divisorSeries_empty, unitSeries_eq] at b
    change T - V 2 T = divisorSeries (({3} : Finset ℕ) : Set ℕ) at a
    change divisorSeries (({3} : Finset ℕ) : Set ℕ) - V 3 (divisorSeries (({3} : Finset ℕ) : Set ℕ)) = _ at b
    rw [← a, Vexpand three_ne_zero, map_sub, ← Vexpand, ← Vexpand, Vcompose three_ne_zero two_ne_zero] at b
    rw [← b]
    ring

/-! ## The numerator also matters -/

/-- **Article I, Section 1, "The numerator also matters"**: the identity
`(2 - X - Y)/((1 - X)(1 - Y)) = 1/(1 - X) + 1/(1 - Y)` in `K(X, Y)`. Uses: none. Difference: none. -/
theorem opening_numerator_identity :
    let x : FractionRing (MvPolynomial (Fin 2) K) := algebraMap (MvPolynomial (Fin 2) K) _ (X 0)
    let y : FractionRing (MvPolynomial (Fin 2) K) := algebraMap (MvPolynomial (Fin 2) K) _ (X 1)
    (2 - x - y) / ((1 - x) * (1 - y)) = 1 / (1 - x) + 1 / (1 - y) := by
  intro x y
  have ne (i : Fin 2) : (1 : FractionRing (MvPolynomial (Fin 2) K)) -
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X i) ≠ 0 := by
    have e : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (1 - X i) =
        1 - algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X i) := by
      rw [map_sub, map_one]
    rw [← e]
    intro h
    have h' := IsFractionRing.injective (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
      (h.trans (map_zero _).symm)
    simpa using congrArg (eval fun _ => (0 : K)) h'
  have hx := ne 0
  have hy := ne 1
  change 1 - x ≠ 0 at hx
  change 1 - y ≠ 0 at hy
  field_simp
  ring

section Quadrant

/-- The two variables. -/
def vX : pair := ⟨2, by simp [pair]⟩
def vY : pair := ⟨3, by simp [pair]⟩

theorem vX_ne_vY : vX ≠ vY := by
  intro h
  exact absurd (congrArg Subtype.val h) (by decide)

theorem pair_cases (p : pair) : p = vX ∨ p = vY := by
  obtain ⟨p, hp⟩ := p
  rcases Finset.mem_insert.mp hp with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h))

/-- The row `∑ a_e X^e`. -/
def rowOf (a : (pair →₀ ℕ) → K) : RowRing pair := a

/-- `(1 - X_p) ∑ a_e X^e` has the coefficients `a_e - a_{e - p}`. -/
theorem coeff_one_sub_mul (p : pair) (a : (pair →₀ ℕ) → K) (e : pair →₀ ℕ) :
    MvPowerSeries.coeff e (((1 - X p : MvPolynomial pair K) : RowRing pair) * rowOf a) =
      a e - if 1 ≤ e p then a (e - Finsupp.single p 1) else 0 := by
  have c : ((1 - X p : MvPolynomial pair K) : RowRing pair) = 1 - MvPowerSeries.X p := by
    change MvPolynomial.coeToMvPowerSeries.ringHom (1 - X p : MvPolynomial pair K) = _
    rw [map_sub, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  rw [c, sub_mul, one_mul, map_sub, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  congr 1
  rw [one_mul]
  have le : Finsupp.single p 1 ≤ e ↔ 1 ≤ e p := Finsupp.single_le_iff
  by_cases h : 1 ≤ e p
  · rw [ite_eq_left h, ite_eq_left (le.mpr h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun x => h (le.mp x))]

theorem remove_one (p q : pair) (ne : p ≠ q) :
    ((1 - X p : MvPolynomial pair K) : RowRing pair) * rowOf (fun _ => 1) =
      rowOf (fun e => if e p = 0 then 1 else 0) ∧
    ((1 - X q : MvPolynomial pair K) : RowRing pair) * rowOf (fun e => if e p = 0 then 1 else 0) = 1 := by
  constructor
  · refine MvPowerSeries.ext fun e => ?_
    rw [coeff_one_sub_mul p (fun _ => 1)]
    change _ = if e p = 0 then (1 : K) else 0
    by_cases h : e p = 0
    · simp [h]
    · simp [h, Nat.one_le_iff_ne_zero]
  · refine MvPowerSeries.ext fun e => ?_
    rw [coeff_one_sub_mul q (fun e => if e p = 0 then 1 else 0), MvPowerSeries.coeff_one]
    have s : (e - Finsupp.single q 1 : pair →₀ ℕ) p = e p := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne ne, Nat.sub_zero]
    rw [s]
    have z : e = 0 ↔ e p = 0 ∧ e q = 0 := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩
        ext r
        rcases pair_cases p with hp | hp <;> rcases pair_cases q with hq | hq <;>
          rcases pair_cases r with hr | hr <;> subst hp <;> subst hq <;> subst hr <;>
          first | exact a | exact b | exact absurd rfl ne
    by_cases a : e p = 0 <;> by_cases b : e q = 0 <;> simp [z, a, b, Nat.one_le_iff_ne_zero]

/-- **Article I, Section 1, "The numerator also matters"**: with `X`, `Y` for `V_2`, `V_3`, let `B₁ = 1/((1 - X)(1 - Y))`
and `B₂ = (2 - X - Y)/((1 - X)(1 - Y))` in `K[[X, Y]]`. The support of `B₁` is the whole quadrant, with all coefficients `1`; the
support of `B₂` is the union of the two axes. Applied to `z/(1 - z)` they give `T_{2,3}` and `T_2 + T_3`. Uses: none.
Difference: none. -/
theorem opening_numerator (B₁ B₂ : RowRing pair)
    (h₁ : (((1 - X vX) * (1 - X vY) : MvPolynomial pair K) : RowRing pair) * B₁ = 1)
    (h₂ : (((1 - X vX) * (1 - X vY) : MvPolynomial pair K) : RowRing pair) * B₂ =
      ((2 - X vX - X vY : MvPolynomial pair K) : RowRing pair)) :
    (∀ e, MvPowerSeries.coeff e B₁ = 1) ∧
    (∀ e, MvPowerSeries.coeff e B₂ ≠ 0 ↔ e vX = 0 ∨ e vY = 0) ∧
    operateRow primePair B₁ (PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹) =
      divisorSeries (({2, 3} : Finset ℕ) : Set ℕ) ∧
    operateRow primePair B₂ (PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹) =
      divisorSeries (({2} : Finset ℕ) : Set ℕ) + divisorSeries (({3} : Finset ℕ) : Set ℕ) := by
  have xy := remove_one vX vY vX_ne_vY
  have yx := remove_one vY vX vX_ne_vY.symm
  have inv : (((1 - X vX) * (1 - X vY) : MvPolynomial pair K) : RowRing pair) * rowOf (fun _ => 1) =
      1 := by
    rw [mul_comm (1 - X vX), MvPolynomial.coe_mul, mul_assoc, xy.1, xy.2]
  have b₁ : B₁ = rowOf (fun _ => 1) := by
    calc B₁ = ((((1 - X vX) * (1 - X vY) : MvPolynomial pair K) : RowRing pair) *
          rowOf (fun _ => 1)) * B₁ := by rw [inv, one_mul]
      _ = rowOf (fun _ => 1) *
          ((((1 - X vX) * (1 - X vY) : MvPolynomial pair K) : RowRing pair) * B₁) := by ring
      _ = _ := by rw [h₁, mul_one]
  have b₂ : B₂ = ((1 - X vX : MvPolynomial pair K) : RowRing pair) * B₁ +
      ((1 - X vY : MvPolynomial pair K) : RowRing pair) * B₁ := by
    calc B₂ = B₁ * ((((1 - X vX) * (1 - X vY) : MvPolynomial pair K) : RowRing pair) * B₂) := by
          rw [← mul_assoc, mul_comm B₁, h₁, one_mul]
      _ = B₁ * (((1 - X vX : MvPolynomial pair K) : RowRing pair) +
          ((1 - X vY : MvPolynomial pair K) : RowRing pair)) := by
          rw [h₂, ← MvPolynomial.coe_add]
          congr 2
          ring
      _ = _ := by ring
  have prime2 : ∀ q ∈ ({2} : Finset ℕ), q.Prime := fun q hq => by
    rw [Finset.mem_singleton.mp hq]
    exact Nat.prime_two
  have prime3 : ∀ q ∈ ({3} : Finset ℕ), q.Prime := fun q hq => by
    rw [Finset.mem_singleton.mp hq]
    exact Nat.prime_three
  have T₁ : operateRow primePair B₁ (PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹) =
      divisorSeries (({2, 3} : Finset ℕ) : Set ℕ) := by
    refine operateRow_from_inverse primePair ((1 - X vX) * (1 - X vY)) B₁ (by rw [mul_comm]; exact h₁) ?_ ?_
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_divisorSeries_finset {2, 3} primePair, ite_eq_left rfl]
    · rw [← opening_divisors_operator.1 pair primePair]
      congr 1
      have u : (Finset.univ : Finset pair) = {vX, vY} := Finset.ext fun p =>
        ⟨fun _ => by
          rcases pair_cases p with rfl | rfl
          exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)],
          fun _ => Finset.mem_univ _⟩
      rw [u, Finset.prod_pair vX_ne_vY]
  refine ⟨fun e => by rw [b₁]; rfl, fun e => ?_, T₁, ?_⟩
  · rw [b₂, b₁, xy.1, yx.1, map_add]
    change ((if e vX = 0 then (1 : K) else 0) + if e vY = 0 then (1 : K) else 0) ≠ 0 ↔ _
    by_cases a : e vX = 0 <;> by_cases b : e vY = 0 <;> simp [a, b]
  · have lin := map_add (operatorSeries primePair (PowerSeries.X * (1 - PowerSeries.X : Series)⁻¹))
      (((1 - X vX : MvPolynomial pair K) : RowRing pair) * B₁)
      (((1 - X vY : MvPolynomial pair K) : RowRing pair) * B₁)
    rw [← b₂] at lin
    change operateRow primePair B₂ _ = operateRow primePair _ _ + operateRow primePair _ _ at lin
    have a := remove_prime Nat.prime_two prime3 (by decide)
    have b := remove_prime Nat.prime_three prime2 (by decide)
    rw [Finset.pair_comm] at b
    change divisorSeries (({2, 3} : Finset ℕ) : Set ℕ) - V 2 (divisorSeries (({2, 3} : Finset ℕ) : Set ℕ)) =
      _ at a
    rw [lin, ← operateRow_polynomial_mul, ← operateRow_polynomial_mul, T₁, opSub, opSub, opOne, opVar,
      opVar, add_comm]
    exact congrArg₂ (· + ·) b a

end Quadrant

end CandidateI.Opening
end
