import CandidateI.Opening.Pascal
import CandidateI.Printed.Widening

/-!
# Short examples of Article I around `g = ∑_{j ≥ 0} z^{2^j}`, and enlarging the set of primes

* `enlarge_rank`, `enlarge_polynomial`: Section 2, for `S ⊆ T` the map `𝒬_S → 𝒬_T` is injective and preserves the rank of a list.
* `lift_example`: Section 2, after Corollary 2.6: the lift of `Y - X` for `f = g + z - 2z²` is not homogeneous.
* `variable_coefficient`: Section 16, "Dependence on the coefficients": `f = (1-2z)g` vanishes at `1/2`.

No external input.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial I4Contacto
open I4Base.Operators (action actionRank actionCriterion polynomialRows)
open I4Descenso.PrintedRotation (widenSymbol widenSymbol_regular)

noncomputable section
namespace CandidateI.Opening

/-! ## Enlarging the set of primes -/

section Enlarge
variable {S T : Alphabet} (incl : S ⊆ T) {L : Labels} {I : Type} [Fintype I]

/-- **Article I, Section 2, definition of `𝒬_S`**: "For `S ⊆ T` the inclusion `𝒬_S → 𝒬_T` preserves the rank of any list."
`A i j ∈ ℛ_S` is the entry `j` of the row `i`, and `widenSymbol` reads it over `T`. Uses: none. Difference: none. -/
theorem enlarge_rank (hs : PrimeSet S) (ht : PrimeSet T) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) :
    I4Base.Operators.classRank (fun i j => widenSymbol incl (A i j)) = I4Base.Operators.classRank A := by
  rw [← actionRank ht _ fun i j => widenSymbol_regular incl (reg i j), ← actionRank hs A reg]
  congr 1
  funext i
  exact Printed.FirstPowers.action_widen incl hs ht (reg i)

/-- The same for classes: a combination of rows over `S` is polynomial exactly when it is polynomial over `T`; so the map
`𝒬_S → 𝒬_T` is injective. Uses: none. -/
theorem enlarge_polynomial (hs : PrimeSet S) (ht : PrimeSet T) (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) (c : I → K) :
    (∀ j, (∑ i, c i • widenSymbol incl (A i j)) ∈ polynomialRows T) ↔
      ∀ j, (∑ i, c i • A i j) ∈ polynomialRows S := by
  rw [← actionCriterion hs A reg c,
    ← actionCriterion ht (fun i j => widenSymbol incl (A i j)) (fun i j => widenSymbol_regular incl (reg i j)) c]
  have e (i : I) : action ht (fun j => widenSymbol incl (A i j)) = action hs (A i) :=
    Printed.FirstPowers.action_widen incl hs ht (reg i)
  simp only [e]

end Enlarge

/-! ## The series `g` -/

open scoped Classical in
/-- `g = ∑_{j ≥ 0} z^{2^j}`. -/
def powersSeries : Series := PowerSeries.mk fun n => if ∃ j : ℕ, n = 2 ^ j then 1 else 0

theorem powers_zero : PowerSeries.constantCoeff powersSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powersSeries, PowerSeries.coeff_mk]
  exact ite_eq_right fun ⟨j, h⟩ => (pow_pos (two_pos (α := ℕ)) j).ne h

/-- `g(z) - g(z²) = z`. -/
theorem powers_step : powersSeries - V 2 powersSeries = PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_
  rw [map_sub, coeff_V, PowerSeries.coeff_X, powersSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases d : 2 ∣ n
  · obtain ⟨m, rfl⟩ := d
    have e : (∃ j : ℕ, 2 * m = 2 ^ j) ↔ ∃ j : ℕ, m = 2 ^ j := by
      constructor
      · rintro ⟨j, h⟩
        rcases j with _ | j
        · rw [pow_zero] at h
          omega
        · rw [pow_succ] at h
          exact ⟨j, by omega⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j + 1, by ring⟩
    rw [ite_eq_left (dvd_mul_right 2 m), Nat.mul_div_cancel_left _ two_pos,
      ite_eq_right (show ¬ 2 * m = 1 by omega)]
    by_cases p : ∃ j : ℕ, m = 2 ^ j
    · rw [ite_eq_left (e.mpr p), ite_eq_left p, sub_self]
    · rw [ite_eq_right fun h => p (e.mp h), ite_eq_right p, sub_self]
  · have e : (∃ j : ℕ, n = 2 ^ j) ↔ n = 1 := by
      constructor
      · rintro ⟨j, h⟩
        rcases j with _ | j
        · simpa using h
        · exact (d ⟨2 ^ j, by rw [h, pow_succ, mul_comm]⟩).elim
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [ite_eq_right d, sub_zero]
    by_cases p : n = 1
    · rw [ite_eq_left (e.mpr p), ite_eq_left p]
    · rw [ite_eq_right fun h => p (e.mp h), ite_eq_right p]

/-- "Its coefficients have arbitrarily long runs of zeros followed by a one, excluding an eventual linear recurrence": `A g` is
not a polynomial when `A ≠ 0`. -/
theorem powers_no_recurrence {A B : Polynomial K} (h : (A : Series) * powersSeries = B) : A = 0 := by
  by_contra A0
  obtain ⟨j, hj⟩ : ∃ j : ℕ, A.natDegree + B.natDegree < 2 ^ j := ⟨_, Nat.lt_two_pow_self⟩
  have dbl : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have c := congrArg (PowerSeries.coeff (2 ^ (j + 1) + A.natTrailingDegree)) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (show B.natDegree < 2 ^ (j + 1) + A.natTrailingDegree by omega),
    Finset.sum_eq_single (A.natTrailingDegree, 2 ^ (j + 1))] at c
  · rw [Polynomial.coeff_coe, powersSeries, PowerSeries.coeff_mk, ite_eq_left ⟨j + 1, rfl⟩, mul_one] at c
    exact A0 (Polynomial.trailingCoeff_eq_zero.mp c)
  · rintro ⟨k, m⟩ hk ne
    have s : k + m = 2 ^ (j + 1) + A.natTrailingDegree := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    rw [Polynomial.coeff_coe, powersSeries, PowerSeries.coeff_mk]
    by_cases k0 : A.coeff k = 0
    · rw [k0, zero_mul]
    have lo : A.natTrailingDegree ≤ k := Polynomial.natTrailingDegree_le_of_ne_zero k0
    have hi : k ≤ A.natDegree := Polynomial.le_natDegree_of_ne_zero k0
    rw [ite_eq_right, mul_zero]
    rintro ⟨e, rfl⟩
    have up : e ≤ j + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).mp (show 2 ^ e ≤ 2 ^ (j + 1) by omega)
    have dn : j < e := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (show 2 ^ j < 2 ^ e by omega)
    obtain rfl : e = j + 1 := by omega
    exact ne (Prod.ext (show k = A.natTrailingDegree by omega) rfl)
  · intro no
    exact (no (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_comm _ _))).elim

theorem V_two_expand (f : Series) : V 2 f = PowerSeries.expand 2 two_ne_zero f := by
  ext n
  rw [coeff_V, PowerSeries.coeff_expand]

section Values
variable {F : Type} [NormedField F] (φ : K →+* F)

theorem powers_absolute [CompleteSpace F] {z : F} (hz : ‖z‖ < 1) : ∃ y, Absolute φ z powersSeries y := by
  have s : Summable fun n => ‖placeTerm φ z powersSeries n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg z) hz)
    rw [placeTerm, powersSeries, PowerSeries.coeff_mk]
    split_ifs
    · rw [map_one, one_mul, norm_pow]
    · rw [map_zero, zero_mul, norm_zero]
      positivity
  exact ⟨_, s.of_norm.hasSum, s⟩

theorem absolute_C (z : F) (c : K) : Absolute φ z (PowerSeries.C c) (φ c) :=
  Absolute.single 0 (by simp [placeTerm]) fun j hj => by simp [placeTerm, PowerSeries.coeff_C, hj]

theorem absolute_X (z : F) : Absolute φ z (PowerSeries.X : Series) z :=
  Absolute.single 1 (by simp [placeTerm]) fun j hj => by simp [placeTerm, PowerSeries.coeff_X, hj]

end Values

/-- **Article I, Section 2, after Corollary 2.6 (`homlift`)**: `g = ∑_{j ≥ 0} z^{2^j}` and `f = g + z - 2z²`. Both `(1-V_2)g = z`
and `(1-V_2)f = 2z - 3z² + 2z⁴` are polynomials; `f(1/2) = g(1/2)`; the relation `Y - X` between the values lifts to
`Y - X - z + 2z²`; and there is no nonzero homogeneous linear relation between `g` and `f` over `K(z)` (denominators cleared).
Uses: none. Difference: none. -/
theorem lift_example :
    let g : Series := powersSeries
    let f : Series := g + PowerSeries.X - PowerSeries.C 2 * PowerSeries.X ^ 2
    (g - V 2 g = PowerSeries.X ∧
      f - V 2 f = PowerSeries.C 2 * PowerSeries.X - PowerSeries.C 3 * PowerSeries.X ^ 2 +
        PowerSeries.C 2 * PowerSeries.X ^ 4) ∧
    (∀ z : ℂ, ‖z‖ < 1 → ∃ y, Absolute embed z g y ∧ Absolute embed z f (y + z - 2 * z ^ 2)) ∧
    (∃ y, Absolute embed (1 / 2) g y ∧ Absolute embed (1 / 2) f y) ∧
    f - g - PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 = 0 ∧
    ∀ A B : Polynomial K, (A : Series) * g + (B : Series) * f = 0 → A = 0 ∧ B = 0 := by
  intro g f
  have step : g - V 2 g = PowerSeries.X := powers_step
  have value (z : ℂ) (hz : ‖z‖ < 1) :
      ∃ y, Absolute embed z g y ∧ Absolute embed z f (y + z - 2 * z ^ 2) := by
    obtain ⟨y, hy⟩ := powers_absolute embed hz
    have sq := (absolute_C embed z (-2)).mul ((absolute_X embed z).mul (absolute_X embed z))
    have h := (hy.add (absolute_X embed z)).add sq
    refine ⟨y, hy, ?_⟩
    have e1 : g + PowerSeries.X + PowerSeries.C (-2) * (PowerSeries.X * PowerSeries.X) = f := by
      simp only [f, map_neg]
      ring
    have e2 : y + z + embed (-2) * (z * z) = y + z - 2 * z ^ 2 := by
      rw [map_neg, map_ofNat]
      ring
    rw [← e1, ← e2]
    exact h
  refine ⟨⟨step, ?_⟩, value, ?_, ?_, fun A B h => ?_⟩
  · have e : V 2 f = V 2 g + PowerSeries.X ^ 2 - PowerSeries.C 2 * PowerSeries.X ^ 4 := by
      simp only [V_two_expand, f, map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X, PowerSeries.expand_C]
      ring
    have three : (PowerSeries.C 3 : Series) = PowerSeries.C 2 + 1 := by
      rw [← map_one PowerSeries.C, ← map_add]
      norm_num
    have two : (PowerSeries.C 2 : Series) = 1 + 1 := by
      rw [← map_one PowerSeries.C, ← map_add]
      norm_num
    rw [e, three, two]
    simp only [f, two]
    linear_combination step
  · obtain ⟨y, h1, h2⟩ := value (1 / 2) (by norm_num)
    refine ⟨y, h1, ?_⟩
    have e : y + 1 / 2 - 2 * (1 / 2 : ℂ) ^ 2 = y := by ring
    rwa [e] at h2
  · simp only [f]
    ring
  · have rel : ((A + B : Polynomial K) : Series) * powersSeries =
        ((-(B * (Polynomial.X - Polynomial.C 2 * Polynomial.X ^ 2)) : Polynomial K) : Series) := by
      simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X,
        Polynomial.coe_C, Polynomial.coe_pow]
      simp only [f, g] at h
      linear_combination h
    have sum := powers_no_recurrence rel
    rw [sum, Polynomial.coe_zero, zero_mul] at rel
    have z : B * (Polynomial.X - Polynomial.C 2 * Polynomial.X ^ 2) = 0 :=
      neg_eq_zero.mp (Polynomial.coe_injective K (rel.symm.trans Polynomial.coe_zero.symm))
    have B0 : B = 0 := by
      refine (mul_eq_zero.mp z).resolve_right fun q => ?_
      have := congrArg (Polynomial.coeff · 1) q
      simp [Polynomial.coeff_X] at this
    rw [B0, add_zero] at sum
    exact ⟨sum, B0⟩

/-- **Article I, Section 16, "Dependence on the coefficients"**: `g = ∑_{j ≥ 0} z^{2^j}` is transcendental over `K(z)` (the
transcendence degree of `K(z)(g)` is one), yet `f = (1-2z)g` vanishes at `1/2` and satisfies
`(1-2z²)f(z) - (1-2z)f(z²) = z(1-2z)(1-2z²)`. Uses: none. Difference: none. -/
theorem variable_coefficient :
    let g : Series := powersSeries
    let f : Series := (1 - PowerSeries.C 2 * PowerSeries.X) * g
    R1.functionalDegree (fun _ : Unit => g) = 1 ∧
    Absolute embed (1 / 2) f 0 ∧
    (1 - PowerSeries.C 2 * PowerSeries.X ^ 2) * f - (1 - PowerSeries.C 2 * PowerSeries.X) * V 2 f =
      PowerSeries.X * (1 - PowerSeries.C 2 * PowerSeries.X) * (1 - PowerSeries.C 2 * PowerSeries.X ^ 2) := by
  intro g f
  refine ⟨?_, ?_, ?_⟩
  · have sol : I4Base.PolynomialSolution SparsePlace.Control.two g := by
      refine ⟨SparsePlace.Control.two_prime, powers_zero, SparsePlace.Control.den, ?_, Polynomial.X, ?_⟩
      · intro h
        have := SparsePlace.Control.den_zero
        rw [h, map_zero] at this
        exact zero_ne_one this
      · rw [SparsePlace.Control.den, opSub, opOne, opVar, Polynomial.coe_X]
        exact powers_step
    rw [I4Base.PrintedFace.functionalDegree SparsePlace.Control.two_prime
      (f := fun _ : Unit => g) fun _ => I4Base.solution sol]
    have ne : cl g ≠ 0 := by
      intro h
      obtain ⟨N, D, hD, e⟩ := (Submodule.Quotient.mk_eq_zero rational).mp h
      rw [powers_no_recurrence e, Polynomial.eval_zero] at hD
      exact hD rfl
    have r : Set.range (cl ∘ fun _ : Unit => g) = {cl g} := Set.range_const
    have one : classRank (fun _ : Unit => g) = 1 := by
      rw [classRank, r]
      exact finrank_span_singleton ne
    rw [one, Nat.cast_one]
  · obtain ⟨y, hy⟩ := powers_absolute embed (z := 1 / 2) (by norm_num)
    have lin := (absolute_C embed (1 / 2) 1).add
      ((absolute_C embed (1 / 2) (-2)).mul (absolute_X embed (1 / 2)))
    have h := lin.mul hy
    have e1 : (PowerSeries.C 1 + PowerSeries.C (-2) * PowerSeries.X) * powersSeries = f := by
      simp only [f, g, map_neg, map_one]
      ring
    have e2 : (embed 1 + embed (-2) * (1 / 2)) * y = 0 := by
      rw [map_one, map_neg, map_ofNat]
      ring
    rw [e1, e2] at h
    exact h
  · have e : V 2 f = (1 - PowerSeries.C 2 * PowerSeries.X ^ 2) * V 2 g := by
      simp only [V_two_expand, f, map_sub, map_mul, map_one, PowerSeries.expand_X, PowerSeries.expand_C]
    have step : g - V 2 g = PowerSeries.X := powers_step
    rw [e]
    simp only [f]
    linear_combination (1 - PowerSeries.C 2 * PowerSeries.X) * (1 - PowerSeries.C 2 * PowerSeries.X ^ 2) * step

end CandidateI.Opening
end
