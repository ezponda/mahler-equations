import CandidateI.FourExamples
import ArticleOne.I4BaseOperators

/-!
# Remark 8.7 (`fourconditions`): the solutions in the examples

Article I, Section 8 (`local.tex`, lines 347 to 367). `CandidateI.FourExamples` proves the statements
on the operators. This file adds the right-hand sides: the symbol of the solution and its `Δ`, the
normalized least common multiple of the reduced denominators, given by its universal property
(`C B` is a polynomial exactly when `Δ ∣ C`).

* `second_example`: `X_t (1 - X_p - X_q)` with right-hand side `V_t Θ` satisfies (c) but not (b);
* `third_example`: `(1 - X_p - X_q)(1 - X_r - X_t)` with right-hand side `(1 - V_r - V_t) Θ` satisfies
  (d), with `Δ = 1 - X_p - X_q`, but not (c), its exponent differences spanning four dimensions.

In the paper `(p, q, r, t) = (2, 3, 5, 7)` and `Θ = Θ_{0,1}`; here the primes and the seed are any.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base.Operators MvPolynomial
open scoped Classical

noncomputable section
namespace CandidateI.Printed.FourConditions

variable {S : Alphabet}

/-- The symbol `1 / (1 - X_p - X_q)`. -/
theorem exists_symbol (p q : S) :
    ∃ B : RowRing S, ((1 - X p - X q : MvPolynomial S K) : RowRing S) * B = 1 := by
  have unit : IsUnit ((1 - X p - X q : MvPolynomial S K) : RowRing S) := by
    refine MvPowerSeries.isUnit_iff_constantCoeff.mpr ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe]
    change IsUnit (constantCoeff (1 - X p - X q : MvPolynomial S K))
    simp
  exact ⟨_, unit.mul_val_inv⟩

/-- For `Δ B = 1`, the polynomials `C` with `C B` polynomial are the multiples of `Δ`. -/
theorem denominator_iff {Δ : MvPolynomial S K} {B : RowRing S} (h : (Δ : RowRing S) * B = 1)
    (C : MvPolynomial S K) : (∃ N : MvPolynomial S K, (C : RowRing S) * B = N) ↔ Δ ∣ C := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, coe_injective S K ?_⟩
    rw [coe_mul, ← hN, mul_left_comm, h, mul_one]
  · rintro ⟨N, rfl⟩
    exact ⟨N, by rw [coe_mul, mul_right_comm, h, one_mul]⟩

/-- The function of a symbol with one nonzero entry, at the seed `Θ`. -/
def oneEntry (hS : PrimeSet S) (Θ : Option Label) (B : RowRing S) : Series :=
  action hS fun _ : ({Θ} : Labels) => B

/-- `P B = R` gives the equation `P(V) F = R(V) Θ` for the function `F` of `B`. -/
theorem equation (hS : PrimeSet S) (Θ : Option Label) {B : RowRing S} {P R : MvPolynomial S K}
    (h : (P : RowRing S) * B = R) :
    applyOp S P (oneEntry hS Θ B) = applyOp S R (basisSeed Θ) := by
  rw [oneEntry, action_clear hS (fun _ : ({Θ} : Labels) => B) P (fun _ => R) fun _ => h, expression,
    Finset.univ_unique, Finset.sum_singleton]
  have : ((default : ({Θ} : Labels)) : Option Label) = Θ :=
    Finset.mem_singleton.mp (default : ({Θ} : Labels)).property
  rw [this]

/-- **Remark 8.7, second example.** The equation `X_t (1 - X_p - X_q)(V) F = V_t Θ` has a solution
`F` with symbol `1/(1 - X_p - X_q)`; it satisfies (c) but not (b). Uses: none. -/
theorem second_example (hS : PrimeSet S) (Θ : Option Label) {p q t : S} (htp : t ≠ p) (htq : t ≠ q)
    (hpq : p ≠ q) :
    (∀ B : RowRing S, ((X t * (1 - X p - X q) : MvPolynomial S K) : RowRing S) * B =
        ((X t : MvPolynomial S K) : RowRing S) ↔
      ((1 - X p - X q : MvPolynomial S K) : RowRing S) * B = 1) ∧
    (∃ B : RowRing S, ((1 - X p - X q : MvPolynomial S K) : RowRing S) * B = 1 ∧
      applyOp S (X t * (1 - X p - X q)) (oneEntry hS Θ B) = applyOp S (X t) (basisSeed Θ)) ∧
    Module.finrank ℚ (Width.diffSpan (X t * (1 - X p - X q) : MvPolynomial S K)) ≤ 2 ∧
    2 < Module.finrank ℚ
      (FourExamples.spanSupp fun _ : Unit => (X t * (1 - X p - X q) : MvPolynomial S K)) := by
  have cancel (B : RowRing S) : ((X t * (1 - X p - X q) : MvPolynomial S K) : RowRing S) * B =
        ((X t : MvPolynomial S K) : RowRing S) ↔
      ((1 - X p - X q : MvPolynomial S K) : RowRing S) * B = 1 := by
    have nz : ((X t : MvPolynomial S K) : RowRing S) ≠ 0 := by
      rw [Ne, coe_eq_zero_iff]
      exact X_ne_zero t
    rw [coe_mul, mul_assoc]
    exact mul_eq_left₀ nz
  obtain ⟨B, hB⟩ := exists_symbol p q
  exact ⟨cancel, ⟨B, hB, equation hS Θ ((cancel B).mpr hB)⟩, FourExamples.ex2_c t p q,
    FourExamples.ex2_not_b t p q htp htq hpq⟩

/-- **Remark 8.7, third example.** The equation
`(1 - X_p - X_q)(1 - X_r - X_t)(V) F = (1 - V_r - V_t) Θ` has a solution `F` with symbol
`1/(1 - X_p - X_q)`, whose `Δ` is `1 - X_p - X_q`; its support spans at most two dimensions, so (d)
holds, while the exponent differences of the operator span four dimensions, so (c) fails.
Uses: none. -/
theorem third_example (hS : PrimeSet S) (Θ : Option Label) {p q r t : S} (hpq : p ≠ q) (hpr : p ≠ r)
    (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t) :
    (∀ B : RowRing S, (((1 - X p - X q) * (1 - X r - X t) : MvPolynomial S K) : RowRing S) * B =
        ((1 - X r - X t : MvPolynomial S K) : RowRing S) ↔
      ((1 - X p - X q : MvPolynomial S K) : RowRing S) * B = 1) ∧
    (∃ B : RowRing S, ((1 - X p - X q : MvPolynomial S K) : RowRing S) * B = 1 ∧
      applyOp S ((1 - X p - X q) * (1 - X r - X t)) (oneEntry hS Θ B) =
        applyOp S (1 - X r - X t) (basisSeed Θ) ∧
      ∀ C : MvPolynomial S K, (∃ N : MvPolynomial S K, (C : RowRing S) * B = N) ↔
        (1 - X p - X q) ∣ C) ∧
    constantCoeff (1 - X p - X q : MvPolynomial S K) = 1 ∧
    Module.finrank ℚ
      (FourExamples.spanSupp fun _ : Unit => (1 - X p - X q : MvPolynomial S K)) ≤ 2 ∧
    4 ≤ Module.finrank ℚ
      (Width.diffSpan ((1 - X p - X q) * (1 - X r - X t) : MvPolynomial S K)) := by
  have cancel (B : RowRing S) :
      (((1 - X p - X q) * (1 - X r - X t) : MvPolynomial S K) : RowRing S) * B =
        ((1 - X r - X t : MvPolynomial S K) : RowRing S) ↔
      ((1 - X p - X q : MvPolynomial S K) : RowRing S) * B = 1 := by
    have nz : ((1 - X r - X t : MvPolynomial S K) : RowRing S) ≠ 0 := by
      rw [Ne, coe_eq_zero_iff]
      exact fun h => FourExamples.lin_constant (K := K) r t (by rw [h, map_zero])
    rw [mul_comm (1 - X p - X q : MvPolynomial S K), coe_mul, mul_assoc]
    exact mul_eq_left₀ nz
  obtain ⟨B, hB⟩ := exists_symbol p q
  exact ⟨cancel, ⟨B, hB, equation hS Θ ((cancel B).mpr hB), denominator_iff hB⟩, by simp,
    FourExamples.lin_b p q, FourExamples.ex3_not_c p q r t hpq hpr hpt hqr hqt hrt⟩

end CandidateI.Printed.FourConditions
