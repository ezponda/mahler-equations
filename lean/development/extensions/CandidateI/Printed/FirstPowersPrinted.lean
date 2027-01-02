import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Printed.Widening
import CandidateI.Printed.Mark

/-!
# Corollary 16.2 (`firstpowers`) as printed: values and functions

Article I, Section 16 (`grids.tex`). `B` is a row over `S`, `B j = num j / den j` in lowest
terms, `P = Δ` is the least common multiple of the denominators with `Δ(0) = 1`, `a ∈ E_Δ` has the largest
index `D = s(a)`, and `N` is any natural number. There is no condition relating `S` and `N`; the enlargement
of `S` is in `CandidateI.Printed.Widening`.

`PrintedValues` contains, for the values `F_B(α^n)`, `1 ≤ n ≤ N`: absolute convergence of the series; the
transcendence degree `N - ⌊N/D⌋`; the basis given by `D ∤ n`; the equations with constants `R_Δ(α^m)`; and
that they generate the ideal of relations. The cases of Proposition 16.1:

* `first_powers_marked`: under (PS), in the given complex embedding (`first_powers_at_point`: at every point
  where the conclusion of Theorem 2.1 (b) holds);
* `first_powers_two`: `E_Δ` spans at most two dimensions, every contracting place;
* `first_powers_only_iota`: only the `ι`-entry of `B` is nonzero, every contracting place
  (`first_powers_only_iota_of`: from input (b) as a hypothesis);
* `first_powers_finite_trace`: `B` satisfies the hypothesis of Theorem 9.2, every contracting place;
* `first_powers_of_z`: the functions `F_B(z^n)` over `k(z)`, for every extension `k` of `ℚ̄`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto I4Contacto.Angles Finset
open BetaI MvPolynomial CandidateI.Powers CandidateI.PowersCases
open I4Descenso.PrintedRotation (widenSymbol widenSymbol_regular)
open scoped Classical

noncomputable section
namespace CandidateI.Printed.FirstPowers

variable {S : Alphabet} {Λ : Labels}

/-- The conclusion of Corollary 16.2 for values, with the convergence of the series. -/
def PrintedValues {F : Type} [NormedField F] (φ : K →+* F) (α : K) (g : Series)
    (P : MvPolynomial S K) (D N : ℕ) : Prop :=
  (∀ n ∈ Icc 1 N, Absolute φ (φ (α ^ n)) g (powVal φ α g n)) ∧ ValueConclusion φ α g P D N

theorem absolute_power {F : Type} [NormedField F] [CompleteSpace F] {g : Series} (sol : SolutionOn S g)
    (φ : K →+* F) {α : K} (lt : ‖φ α‖ < 1) {n : ℕ} (hn : 0 < n) :
    Absolute φ (φ (α ^ n)) g (powVal φ α g n) := by
  have hz : ‖φ (α ^ n)‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) lt hn.ne'
  exact Places.absolute sol.1 (fun _ : Unit => sol) φ hz ()

/-- The conclusion of Theorem 2.1 (b) at a point, in the form used here. -/
theorem rank_at_point {α : K} (pt : AtPoint S α) {I : Type} [Fintype I] (f : I → Series)
    (sol : ∀ i, SolutionOn S (f i)) :
    I4Descenso.Specialization.RankAndIdeal embed f α (values51 embed α f) := by
  obtain ⟨_, y, vals, h⟩ := pt I f sol
  have e : values51 embed α f = y := funext fun i => (vals i).tsum_eq
  rw [e]
  exact h

section Data

variable (hs : PrimeSet S) (B : Λ → RowRing S)
  (den num : Λ → MvPolynomial S K) (eq : ∀ j, (den j : RowRing S) * B j = num j)
  (red : ∀ j, IsRelPrime (den j) (num j)) (P : MvPolynomial S K)
  (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ P ∣ C) (unit : constantCoeff P = 1)
  (a : Expn S) (ha : a ∈ P.support) (pa : ∀ i ∈ P.support, index S i ≤ index S a) (N : ℕ)

include eq lcm unit in
theorem row_regular (j : Λ) : RegularOperator S (B j) := by
  obtain ⟨w, hw⟩ := Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)
  exact ⟨w, P, unit, hw⟩

include lcm unit in
theorem denominator_ne_zero (j : Λ) : den j ≠ 0 := by
  intro z
  have h := (lcm P).mpr (dvd_refl P) j
  rw [z, zero_dvd_iff] at h
  rw [h, map_zero] at unit
  exact zero_ne_one unit

include eq red lcm unit ha pa in
/-- The conclusion for values from the specialization of the lists of dilates, for every `S`. -/
theorem printed_values {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K}
    (lt : ‖φ α‖ < 1) (spec : ∀ U ⊆ Icc 1 N, DilatesSpecialize φ α (action hs B) U) :
    PrintedValues φ α (action hs B) P (index S a) N := by
  have reg := row_regular B den num eq P lcm unit
  have act := action_widen (subset_larger S N) hs (larger_prime hs N) reg
  refine ⟨fun n hn => absolute_power (solutions hs (fun _ : Unit => B) (fun _ => reg) ()) φ lt
    (mem_Icc.mp hn).1, ?_⟩
  refine values_of_larger (subset_larger S N) hs (larger_prime hs N) φ (action_zero hs B) P a ?_
  rw [← act]
  refine values_of_specialization (larger_prime hs N) _
    (fun j => widen (subset_larger S N) (den j)) (fun j => widen (subset_larger S N) (num j))
    (fun j => widen_clear _ (eq j))
    (fun j => widen_coprime _ (denominator_ne_zero den P lcm unit j) (red j)) _ (widen_lcm _ lcm)
    (widen_unit _ unit) _ (lift_mem _ ha) (lift_max _ pa) N (primes_larger S N) φ lt ?_
  rw [act]
  exact spec

include eq red lcm unit ha pa in
/-- Corollary 16.2 for values at every point `0 < |α| < 1` where the conclusion of Theorem 2.1 (b) holds for
all alphabets. Uses: none. -/
theorem first_powers_at_point {α : K} (lt : ‖embed α‖ < 1) (pt : ∀ T : Alphabet, AtPoint T α) :
    PrintedValues embed α (action hs B) P (index S a) N := by
  refine printed_values hs B den num eq red P lcm unit a ha pa N embed lt fun U hU => ?_
  have act := action_widen (subset_larger S N) hs (larger_prime hs N)
    (row_regular B den num eq P lcm unit)
  obtain ⟨u, hu⟩ := exists_labels (larger_prime hs N) (primes_larger S N)
  rw [← act]
  refine rank_at_point (pt (larger S N)) _ fun n => ?_
  rw [← PowerBasis.shiftEq (larger_prime hs N) _ u n.val (hu n.val (hU n.2))]
  exact shift_solution (larger_prime hs N) _
    (fun j => widen (subset_larger S N) (den j)) (fun j => widen (subset_larger S N) (num j))
    (fun j => widen_clear _ (eq j)) (widen (subset_larger S N) P) (widen_lcm _ lcm)
    (widen_unit _ unit) n.val

include eq red lcm unit ha pa in
/-- **Corollary 16.2, values, under (PS)**: the first case of Proposition 16.1, in the given complex
embedding, with no condition on `B`. Uses: input (a), through Theorem 2.1 (b). -/
theorem first_powers_marked [ExternalInput.Evertse] {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) {e : ℕ} (he : 1 ≤ e)
    (mark : PisotSalem α e) : PrintedValues embed α (action hs B) P (index S a) N :=
  first_powers_at_point hs B den num eq red P lcm unit a ha pa N lt
    (markedAtPoint α e ⟨⟨nz, lt⟩, he, mark.1, mark.2⟩)

variable {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
  (φ : K →+* I4Descenso.evaluationField v) {α : K}

include eq red lcm unit ha pa in
/-- **Corollary 16.2, values, `E_Δ` spans at most two dimensions**: every contracting place of every nonzero
algebraic `α`. Uses: none. -/
theorem first_powers_two (hd : Bridge.dim P.support ≤ 2) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    PrintedValues φ α (action hs B) P (index S a) N := by
  refine printed_values hs B den num eq red P lcm unit a ha pa N φ lt fun U hU => ?_
  rw [← action_widen (subset_larger S N) hs (larger_prime hs N) (row_regular B den num eq P lcm unit)]
  exact spec_twoDirections (larger_prime hs N) _
    (fun j => widen (subset_larger S N) (den j)) (fun j => widen (subset_larger S N) (num j))
    (fun j => widen_clear _ (eq j)) (widen (subset_larger S N) P) (widen_lcm _ lcm)
    (widen_unit _ unit) ((dim_widen _ P).trans hd) v φ nz lt (fun _ hn => (mem_Icc.mp (hU hn)).1)
    fun n hn => primes_larger S N n (hU hn)

include eq red lcm unit ha pa in
/-- Corollary 16.2, values, only the `ι`-entry of `B` nonzero, from input (b) as a hypothesis. -/
theorem first_powers_only_iota_of (mat : I4Base.AllPrimeLogs)
    (iota : ∀ j : Λ, j.val ≠ none → B j = 0) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    PrintedValues φ α (action hs B) P (index S a) N := by
  refine printed_values hs B den num eq red P lcm unit a ha pa N φ lt fun U hU => ?_
  rw [← action_widen (subset_larger S N) hs (larger_prime hs N) (row_regular B den num eq P lcm unit)]
  have unit' := widen_unit (subset_larger S N) unit
  refine PlaceCompositions.spec_iota mat (larger_prime hs N) _ (widen (subset_larger S N) P) ?_
    (fun j => Symbols.clear_of_dvd (widen_clear _ (eq j))
      ((widen_lcm _ lcm _).mpr (dvd_refl _) j)) (fun j hj => ?_) v φ nz lt
    (fun _ hn => (mem_Icc.mp (hU hn)).1) fun n hn => primes_larger S N n (hU hn)
  · intro z
    rw [z, map_zero] at unit'
    exact zero_ne_one unit'
  · rw [iota j hj]
    exact map_zero (MvPowerSeries.rename (includePrime (subset_larger S N)))

include eq red lcm unit ha pa in
/-- **Corollary 16.2, values, only the `ι`-entry of `B` nonzero**: every contracting place of every nonzero
algebraic `α`. Uses: input (b), through Theorem A(3). -/
theorem first_powers_only_iota [ExternalInput.Logarithms] (iota : ∀ j : Λ, j.val ≠ none → B j = 0) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    PrintedValues φ α (action hs B) P (index S a) N :=
  first_powers_only_iota_of hs B den num eq red P lcm unit a ha pa N v φ Port103.realQ iota nz lt

include eq red lcm unit ha pa in
/-- **Corollary 16.2, values, hypothesis of Theorem 9.2**: the trace of the support of `B` at some prime `p`
is finite; every contracting place of every nonzero algebraic `α`. Uses: none. -/
theorem first_powers_finite_trace {p : ℕ} (hp : p.Prime)
    (fin : (Thin.Final.trace (fun _ : Unit => B) p).Finite) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    PrintedValues φ α (action hs B) P (index S a) N := by
  refine printed_values hs B den num eq red P lcm unit a ha pa N φ lt ?_
  have reg := row_regular B den num eq P lcm unit
  rw [← action_widen (subset_larger S N) hs (larger_prime hs N) reg]
  exact Thin.Cons.thinDilates_of_thin Thin.Final.thin_ac_proved (larger_prime hs N) _
    (fun j => widenSymbol_regular (subset_larger S N) (reg j)) hp
    (trace_widenList (subset_larger S N) hs (fun _ : Unit => B) fin) N (primes_larger S N) v φ nz lt

include eq red lcm unit ha pa in
/-- **Corollary 16.2, functions**: the assertions hold for the functions `F_B(z^n)`, `1 ≤ n ≤ N`, over `k(z)`,
for every extension `k` of `ℚ̄` (`ℂ` in the paper). Uses: none. -/
theorem first_powers_of_z (k : Type) [Field k] [Algebra K k] :
    FunctionConclusion (action hs B) P (index S a) N k := by
  refine functions_of_larger (subset_larger S N) hs (larger_prime hs N) (action_zero hs B) P a k ?_
  rw [← action_widen (subset_larger S N) hs (larger_prime hs N) (row_regular B den num eq P lcm unit)]
  exact first_powers_functions (larger_prime hs N) _
    (fun j => widen (subset_larger S N) (den j)) (fun j => widen (subset_larger S N) (num j))
    (fun j => widen_clear _ (eq j))
    (fun j => widen_coprime _ (denominator_ne_zero den P lcm unit j) (red j)) _ (widen_lcm _ lcm)
    (widen_unit _ unit) _ (lift_mem _ ha) (lift_max _ pa) N (primes_larger S N) k

end Data

end CandidateI.Printed.FirstPowers
