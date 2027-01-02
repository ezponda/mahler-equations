import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Printed.FirstPowersPrinted
import CandidateI.Printed.JetValues

/-!
# Corollary 16.2 (`firstpowers`), last sentence, as printed

Article I, Section 16 (`grids.tex`): "If `B` has a single nonzero entry, at a seed
`Θ_{k,χ}`, then adjoining the Euler or the ordinary derivatives through order `J` at the same arguments
multiplies the transcendence degree by `J + 1`, and the entries with `D ∤ n` still form a transcendence
basis."

`b` is the nonzero entry, at the seed `Θ = some θ`; `b = num / P` in lowest terms, `Δ = P`, `P(0) = 1`;
`a ∈ E_Δ` has the largest index `D = s(a)`. There is no condition relating `S` and `N`. `F = F_B` is
`single hs θ b`, `θ^j F` is `euler j F` and `F^{(j)}` is `ordinary j F`.

`PrintedJets` contains, for `1 ≤ n ≤ N` and `j ≤ J`: absolute convergence of the series of `(θ^j F)(α^n)` and
`F^{(j)}(α^n)`; and, for the Euler and for the ordinary derivatives, the transcendence degree
`(J + 1)(N - ⌊N/D⌋)` and the basis given by `D ∤ n`. The cases of Proposition 16.1:

* `jets_marked`: under (PS), in the given complex embedding (`jets_at_point`: at every point where the
  conclusion of Theorem 2.1 (b) holds);
* `jets_two`: `E_Δ` spans at most two dimensions, every contracting place;
* `jets_finite_trace`: `B` satisfies the hypothesis of Theorem 9.2, every contracting place;
* `jets_of_z`: the functions `(θ^j F)(z^n)` and `F^{(j)}(z^n)` over `k(z)`.

The case "only the `ι`-entry of `B` is nonzero" does not occur: `ι` is not a seed `Θ_{k,χ}`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto I4Contacto.Angles Finset
open BetaI MvPolynomial CandidateI.Powers CandidateI.PowersCases
open I4Descenso.PrintedRotation (widenSymbol widenSymbol_regular)
open scoped Classical

noncomputable section
namespace CandidateI.Printed.FirstPowers

variable {S T : Alphabet}

/-- The conclusion on degree and basis, for the Euler and for the ordinary derivatives of `g`. -/
def JetPair {F : Type} [NormedField F] (φ : K →+* F) (α : K) (g : Series) (D N J : ℕ) : Prop :=
  letI := φ.toAlgebra
  JetConclusion K D N J (fun n j => powVal φ α (euler j g) n) ∧
    JetConclusion K D N J (fun n j => powVal φ α (ordinary j g) n)

/-- The conclusion of the last sentence of Corollary 16.2 for values, with the convergence of the
series. -/
def PrintedJets {F : Type} [NormedField F] (φ : K →+* F) (α : K) (g : Series) (D N J : ℕ) : Prop :=
  (∀ n ∈ Icc 1 N, ∀ j, Absolute φ (φ (α ^ n)) (euler j g) (powVal φ α (euler j g) n) ∧
    Absolute φ (φ (α ^ n)) (ordinary j g) (powVal φ α (ordinary j g) n)) ∧ JetPair φ α g D N J

/-- Enlarging `S` does not change the function. -/
theorem single_widen (incl : S ⊆ T) (hs : PrimeSet S) (ht : PrimeSet T) (θ : Label) {b : RowRing S}
    (reg : RegularOperator S b) : single ht θ (widenSymbol incl b) = single hs θ b :=
  Thin.Final.widen_action incl hs ht (A := fun (_ : Unit) (_ : ({some θ} : Labels)) => b)
    (fun _ _ => reg) ()

section Data

variable (hs : PrimeSet S) (θ : Label) (b : RowRing S) (P num : MvPolynomial S K)
  (eq : (P : RowRing S) * b = num) (red : IsRelPrime P num) (unit : constantCoeff P = 1)
  (a : Expn S) (ha : a ∈ P.support) (pa : ∀ i ∈ P.support, index S i ≤ index S a) (J N : ℕ)

include unit in
theorem jet_denominator : P ≠ 0 := by
  rintro rfl
  rw [map_zero] at unit
  exact zero_ne_one unit

include eq unit in
/-- The conclusion over the larger alphabet, with the convergence, is the printed conclusion. -/
theorem printed_jets {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1)
    (h : JetPair φ α (single (larger_prime hs N) θ (widenSymbol (subset_larger S N) b))
      (index (larger S N) (lift (subset_larger S N) a)) N J) :
    PrintedJets φ α (single hs θ b) (index S a) N J := by
  rw [single_widen (subset_larger S N) hs (larger_prime hs N) θ ⟨num, P, unit, eq⟩, index_widen] at h
  refine ⟨fun n hn j => ?_, h⟩
  have conv (i : ℕ) : Absolute φ (φ (α ^ n)) (euler i (single hs θ b))
      (powVal φ α (euler i (single hs θ b)) n) :=
    absolute_power (jet_solution hs θ b P num eq unit i) φ lt (mem_Icc.mp hn).1
  have z0 : φ (α ^ n) ≠ 0 := (map_ne_zero φ).mpr (pow_ne_zero n nz)
  have sum := ordinary_summable φ z0 (fun i => (conv i).2) j
  exact ⟨conv j, sum.of_norm.hasSum, sum⟩

include eq red unit ha pa in
/-- The last sentence of Corollary 16.2 for values at every point `0 < |α| < 1` where the conclusion of
Theorem 2.1 (b) holds for all alphabets. Uses: none. -/
theorem jets_at_point {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) (pt : ∀ T : Alphabet, AtPoint T α) :
    PrintedJets embed α (single hs θ b) (index S a) N J := by
  refine printed_jets hs θ b P num eq unit a J N embed nz lt ?_
  obtain ⟨u, hu⟩ := exists_labels (larger_prime hs N) (primes_larger S N)
  have eq' := widen_clear (subset_larger S N) eq
  have unit' := widen_unit (subset_larger S N) unit
  exact jets_of_specialization (larger_prime hs N) θ _ _ _ eq'
    (widen_coprime _ (jet_denominator P unit) red) unit' _ (lift_mem _ ha) (lift_max _ pa) J N hu embed
    nz lt fun I _ n j _ => rank_at_point (pt (larger S N)) _
      (solutions (larger_prime hs N) _ fun i l => jet_regular θ _ _ _ eq' unit' J (j i) l (n i))

include eq red unit ha pa in
/-- **Corollary 16.2, derivatives, values, under (PS)**, in the given complex embedding. Uses: input (a),
through Theorem 2.1 (b). -/
theorem jets_marked [ExternalInput.Evertse] {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) {e : ℕ} (he : 1 ≤ e)
    (mark : PisotSalem α e) : PrintedJets embed α (single hs θ b) (index S a) N J :=
  jets_at_point hs θ b P num eq red unit a ha pa J N nz lt
    (markedAtPoint α e ⟨⟨nz, lt⟩, he, mark.1, mark.2⟩)

variable {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
  (φ : K →+* I4Descenso.evaluationField v) {α : K}

include eq red unit ha pa in
/-- **Corollary 16.2, derivatives, values, `E_Δ` spans at most two dimensions**: every contracting place of
every nonzero algebraic `α`. Uses: none. -/
theorem jets_two (hd : Bridge.dim P.support ≤ 2) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    PrintedJets φ α (single hs θ b) (index S a) N J :=
  printed_jets hs θ b P num eq unit a J N φ nz lt
    (jets_two_directions (larger_prime hs N) θ _ _ _ (widen_clear (subset_larger S N) eq)
      (widen_coprime _ (jet_denominator P unit) red) (widen_unit _ unit) _ (lift_mem _ ha)
      (lift_max _ pa) J N (primes_larger S N) v φ ((dim_widen _ P).trans hd) nz lt)

include eq red unit ha pa in
/-- **Corollary 16.2, derivatives, values, hypothesis of Theorem 9.2**: the trace of the support of `B` at
some prime `p` is finite; every contracting place of every nonzero algebraic `α`. Uses: none. -/
theorem jets_finite_trace {p : ℕ} (hp : p.Prime)
    (fin : (Thin.Final.trace (fun (_ : Unit) (_ : ({some θ} : Labels)) => b) p).Finite) (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) : PrintedJets φ α (single hs θ b) (index S a) N J :=
  printed_jets hs θ b P num eq unit a J N φ nz lt
    (jets_thin (larger_prime hs N) θ _ _ _ (widen_clear (subset_larger S N) eq)
      (widen_coprime _ (jet_denominator P unit) red) (widen_unit _ unit) _ (lift_mem _ ha)
      (lift_max _ pa) J N (primes_larger S N) v φ hp (trace_widenList (subset_larger S N) hs _ fin) nz lt)

include eq red unit ha pa in
/-- **Corollary 16.2, derivatives, functions**: the functions `(θ^j F)(z^n)`, and the functions
`F^{(j)}(z^n)`, over `k(z)`, for every extension `k` of `ℚ̄`. Uses: none. -/
theorem jets_of_z (k : Type) [Field k] [Algebra K k] :
    letI : Algebra (Functional.Rat k) (LaurentSeries k) := CoeffExtension.rationalLaurent.toAlgebra
    JetConclusion (Functional.Rat k) (index S a) N J
        (fun n j => Functional.formalMap (K := K) (L := k) (V n (euler j (single hs θ b)))) ∧
      JetConclusion (Functional.Rat k) (index S a) N J
        (fun n j => Functional.formalMap (K := K) (L := k) (V n (ordinary j (single hs θ b)))) := by
  have h := jets_functions (larger_prime hs N) θ _ _ _ (widen_clear (subset_larger S N) eq)
    (widen_coprime _ (jet_denominator P unit) red) (widen_unit _ unit) _ (lift_mem _ ha)
    (lift_max _ pa) J N (primes_larger S N) k
  rw [single_widen (subset_larger S N) hs (larger_prime hs N) θ ⟨num, P, unit, eq⟩, index_widen] at h
  exact h

end Data

end CandidateI.Printed.FirstPowers
