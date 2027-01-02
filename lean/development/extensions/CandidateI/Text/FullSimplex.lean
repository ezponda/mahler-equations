import CandidateI.Sections.ThreePrime
import CandidateI.Opening.Grid
import CandidateI.FourExamples

/-!
# Article I: the symbol `1/(1 - ∑_{p ∈ S} X_p)` lies outside the support criteria when `|S| ≥ 3`

Section 1, "Ordered factorizations", last sentence: "For `|S_i| ≥ 3` the limiting support of `G_{S_i}` is the whole simplex, so none of the support
criteria above applies". Section 1, "What remains open", the same sentence for `F_{2,3,5}`.

The support of a list and the criteria depend on the symbol, and not on the seed `Θ` to which it is applied. So there is one theorem,
`no_support_criterion`, for every seed. The series `G_S` is the case `Θ = ι` (`ordered_symbol`), and `F_{2,3,5}` is the case `S = {2,3,5}`,
`Θ = z/(1 - z)` (`solution_symbol`).

The criteria are Theorem A(1), Theorem 2.8, Theorem 6.3, Corollary 8.3 and Theorem 9.2. No external input is used.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial
open I4Base.Operators (action actionCriterion action_zero mem_polynomialRows)
open CandidateI CandidateI.Thin CandidateI.Thin.Final CandidateI.Sections
open CandidateI.Trace.Cones CandidateI.Trace.Entries CandidateI.Trace.Examples
open scoped Classical

namespace CandidateI.Text.FullSimplex
noncomputable section

variable {S : Alphabet}

/-- The polynomial `1 - ∑_{p ∈ S} X_p`. -/
def denominator (S : Alphabet) : MvPolynomial S K := 1 - ∑ p : S, X p

/-- The list that consists of the symbol `1/(1 - ∑_{p ∈ S} X_p)` at the seed `Θ`. -/
def symbol (S : Alphabet) (Θ : Option Label) : Unit → (({Θ} : Labels) : Type) → RowRing S :=
  column Θ fun _ : Unit => (denominator S : RowRing S)⁻¹

theorem denominator_constant : constantCoeff (denominator S) = 1 := by
  simp [denominator]

theorem denominator_ne_zero : denominator S ≠ 0 := fun h => by
  have e := denominator_constant (S := S)
  rw [h, map_zero] at e
  exact zero_ne_one e

theorem denominator_coe : (denominator S : RowRing S) = 1 - ∑ p : S, MvPowerSeries.X p := by
  change MvPolynomial.coeToMvPowerSeries.ringHom (1 - ∑ p : S, (X p : MvPolynomial S K)) = _
  rw [map_sub, map_one, map_sum]
  refine congrArg (1 - ·) (Finset.sum_congr rfl fun p _ => ?_)
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

theorem inverse : (denominator S : RowRing S) * (denominator S : RowRing S)⁻¹ = 1 := by
  refine MvPowerSeries.mul_inv_cancel _ ?_
  rw [denominator_coe]
  simp

/-- The list of the exponent vectors of the variables. -/
def points (S : Alphabet) : Fin S.card → S := S.equivFin.symm

theorem symbol_geo : (denominator S : RowRing S)⁻¹ = geo (axes (points S)) := by
  rw [denominator_coe, geo, ← Equiv.sum_comp S.equivFin.symm]
  rfl

theorem symbol_eq (Θ : Option Label) : symbol S Θ = column Θ fun _ : Unit => geo (axes (points S)) := by
  rw [symbol, symbol_geo]

theorem regular (Θ : Option Label) (i : Unit) (j : (({Θ} : Labels) : Type)) : RegularOperator S (symbol S Θ i j) :=
  ⟨1, denominator S, denominator_constant, by rw [MvPolynomial.coe_one]; exact inverse⟩

/-- A solution of `F = Θ + ∑_{p ∈ S} F(z^p)` with `F(0) = 0` has the symbol `1/(1 - ∑_{p ∈ S} X_p)` at `Θ`. -/
theorem solution_symbol (hS : PrimeSet S) (Θ : Option Label) {F : Series} (zero : PowerSeries.constantCoeff F = 0)
    (eq : F = basisSeed Θ + ∑ p : S, V p F) : F = action hS (symbol S Θ ()) := by
  rw [symbol_eq]
  refine action_geo hS Θ (axes_ne (points S)) zero ?_
  simp only [index_axes]
  rw [show ∑ x, V (points S x) F = ∑ p : S, V p F from Equiv.sum_comp S.equivFin.symm fun p : S => V p F]
  exact eq

/-- The series of a symbol `B` at one seed `Θ` is `B(V) Θ`. -/
theorem action_column (hS : PrimeSet S) (Θ : Option Label) (B : RowRing S) :
    action hS (column Θ (fun _ : Unit => B) ()) = operateRow hS B (basisSeed Θ) :=
  (Finset.sum_coe_sort ({Θ} : Labels) fun j => operateRow hS B (basisSeed j)).trans (Finset.sum_singleton _ _)

/-- The generating series `G_S` of the numbers of ordered factorizations has this symbol at the seed `ι(z) = z`. -/
theorem ordered_symbol (hS : PrimeSet S) : Opening.orderedSeries S = action hS (symbol S none ()) := by
  have inv : (Opening.orderedDen S S : RowRing S) * (denominator S : RowRing S)⁻¹ = 1 := by
    have e : Opening.orderedDen S S = denominator S := by
      rw [Opening.orderedDen, denominator]
      exact congrArg (1 - ·) (Finset.sum_congr rfl fun p _ => ite_eq_left p.2)
    rw [e]
    exact inverse
  rw [Opening.ordered_symbol hS subset_rfl inv, symbol, action_column, I4Base.SeedBox.impulseSeed_eq_X]

/-- The support is the set of all products of powers of the primes of `S`. -/
theorem mem_support (hS : PrimeSet S) (Θ : Option Label) (a : S →₀ ℕ) : index S a ∈ listSupport (symbol S Θ) := by
  rw [symbol_eq, geo_list hS Θ (axes_ne (points S))]
  refine ⟨fun k => a (points S k), ?_⟩
  simp only [index_axes]
  exact (Equiv.prod_comp S.equivFin.symm fun p : S => (p : ℕ) ^ a p).symm

/-- The limiting support is the whole simplex. -/
theorem limiting (hS : PrimeSet S) (Θ : Option Label) : limitingSupport (symbol S Θ) = Fam.simplex S := by
  rw [symbol_eq, axes_limiting hS Θ (points S), simplex_eq]
  exact congrArg _ (S.equivFin.symm.surjective.range_comp fun p => (Pi.single p 1 : S → ℝ))

theorem vertex (q : S) : (Pi.single q 1 : S → ℝ) ∈ Fam.simplex S := by
  rw [simplex_eq]
  exact subset_convexHull ℝ _ ⟨q, rfl⟩

/-- Outside one prime there are two others. -/
theorem two_others (three : 3 ≤ S.card) (P : S) : ∃ q r : S, q ≠ r ∧ P ≠ q ∧ P ≠ r := by
  have card : 1 < ((Finset.univ : Finset S).erase P).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
    omega
  obtain ⟨q, hq, r, hr, ne⟩ := Finset.one_lt_card.mp card
  exact ⟨q, r, ne, (Finset.ne_of_mem_erase hq).symm, (Finset.ne_of_mem_erase hr).symm⟩

/-- Every trace contains an edge of the simplex. -/
theorem trace_infinite (hS : PrimeSet S) (three : 3 ≤ S.card) (Θ : Option Label) (p : ℕ) :
    (trace (symbol S Θ) p).Infinite := by
  obtain ⟨q, r, ne, out⟩ : ∃ q r : S, q ≠ r ∧ ∀ h : p ∈ S, (⟨p, h⟩ : S) ≠ q ∧ (⟨p, h⟩ : S) ≠ r := by
    by_cases hp : p ∈ S
    · obtain ⟨q, r, ne, h⟩ := two_others three ⟨p, hp⟩
      exact ⟨q, r, ne, fun _ => h⟩
    · have pos : 0 < Fintype.card S := by rw [Fintype.card_coe]; omega
      obtain ⟨q, r, ne, -⟩ := two_others three (Classical.choice (Fintype.card_pos_iff.mp pos))
      exact ⟨q, r, ne, fun h => absurd h hp⟩
  refine (edge_infinite ne).mono fun x hx => ⟨?_, fun h => ?_⟩
  · rw [limiting hS Θ]
    have convex : Convex ℝ (Fam.simplex S) := by
      rw [simplex_eq]
      exact convex_convexHull ℝ _
    exact convex.segment_subset (vertex q) (vertex r) hx
  · obtain ⟨u, w, -, -, -, rfl⟩ := hx
    simp [Pi.single_eq_of_ne (out h).1, Pi.single_eq_of_ne (out h).2]

/-- No finite family of regions `{x ≥ b_i}` of total cost less than one covers the simplex. -/
theorem no_strict_cover (hS : PrimeSet S) (three : 3 ≤ S.card) (Θ : Option Label) : ¬ StrictCover (symbol S Θ) := by
  rintro ⟨ι, _, b, pos, le, strict, cover⟩
  have card : 0 < Fintype.card S := by rw [Fintype.card_coe]; omega
  let P : S := Classical.choice (Fintype.card_pos_iff.mp card)
  refine absurd strict (not_lt.mpr ?_)
  refine CandidateI.Trace.NoCover.no_cover (Λ := Fam.simplex S) ?_ ⟨_, vertex P⟩ (fun x hx => hx.2) (fun p => ?_) b pos le
    fun x hx => cover x ?_
  · rw [simplex_eq]
    exact (convex_convexHull ℝ _).isPreconnected
  · obtain ⟨q, -, -, ne, -⟩ := two_others three p
    exact ⟨_, vertex q, Pi.single_eq_of_ne ne _⟩
  · rw [PrincipalNotation.limit_mem, limiting hS Θ]
    exact hx

/-- The support condition of Theorem 2.8 fails for every pair of primes, all constants and all finite families of bases. -/
theorem no_face (hS : PrimeSet S) (three : 3 ≤ S.card) (Θ : Option Label) {P Q : S} (PQ : P ≠ Q) {c Γ : ℝ} (hc : 0 < c)
    (hΓ : 1 ≤ Γ) {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ i, 1 < b i) :
    ¬ ∀ s ∈ listSupport (symbol S Θ),
      (s : ℝ) / (((P : ℕ) : ℝ) ^ s.factorization P * ((Q : ℕ) : ℝ) ^ s.factorization Q) ≤ Γ ∨
      c * Real.log s - Γ ≤ (s.factorization P : ℝ) * Real.log ((P : ℕ) : ℝ) ∨
      ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j := by
  obtain ⟨R, PR, QR⟩ : ∃ R : S, P ≠ R ∧ Q ≠ R := by
    obtain ⟨q, r, ne, Pq, Pr⟩ := two_others three P
    by_cases h : Q = q
    · exact ⟨r, Pr, h ▸ ne⟩
    · exact ⟨q, Pq, h⟩
  let a : ℕ → S →₀ ℕ := fun k => Finsupp.equivFunOnFinite.symm fun ℓ => if ℓ = P then k else k ^ 2
  have val (k : ℕ) (ℓ : S) : a k ℓ = if ℓ = P then k else k ^ 2 := rfl
  refine Printed.not_face hS (φ := R) PQ PR QR (listSupport (symbol S Θ)) a (fun k => by rw [val, ite_eq_left rfl])
    (fun k => by rw [val, ite_eq_right PR.symm]) (fun k => ?_) (fun k => mem_support hS Θ (a k)) hc hΓ b hb
  rw [val, ite_eq_right PR.symm]
  exact Nat.le_self_pow two_ne_zero k

/-- The exponent vectors of `1 - ∑_{p ∈ S} X_p` span `ℚ^S`. -/
theorem exponents_span : Width.diffSpan (denominator S) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  have e : v = ∑ p, v p • (Pi.single p 1 : S → ℚ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  have nz : constantCoeff (denominator S) ≠ 0 := by rw [denominator_constant]; exact one_ne_zero
  rw [Width.diffSpan_eq_span nz]
  refine Submodule.subset_span ⟨Finsupp.single p 1, ?_, FourExamples.vec_single p⟩
  rw [Finset.mem_coe, mem_support_iff, denominator, coeff_sub, coeff_sum]
  have h0 : (0 : S →₀ ℕ) ≠ Finsupp.single p 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have h1 (q : S) : (X q : MvPolynomial S K).coeff (Finsupp.single p 1) = if q = p then 1 else 0 := by
    rw [coeff_X]
    exact ite_congr (propext (Finsupp.single_left_inj one_ne_zero)) (fun _ => rfl) fun _ => rfl
  simp only [MvPolynomial.coeff_one, ite_eq_right h0, h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- Every equation `P(V) F = R` of the article satisfied by the function `F` of this symbol has `1 - ∑_{p ∈ S} X_p ∣ P`, so the exponent
differences of `P` span `|S|` dimensions. -/
theorem every_operator (hS : PrimeSet S) (Θ : Option Label) {P : MvPolynomial S K} (nz : P ≠ 0)
    (rhs : AllowedRHS (applyOp S P (action hS (symbol S Θ ())))) :
    Module.finrank ℚ (Width.diffSpan P) = S.card := by
  have rat : action hS (column Θ (fun _ : Unit => (P : RowRing S) * (denominator S : RowRing S)⁻¹) ()) ∈ rational := by
    obtain ⟨-, N, D, rep, -⟩ := rhs
    rw [symbol, action_column, operateRow_polynomial_mul] at rep
    rw [action_column]
    exact ⟨N, D, rep⟩
  have regP : RegularOperator S ((P : RowRing S) * (denominator S : RowRing S)⁻¹) :=
    ⟨P, denominator S, denominator_constant, by rw [mul_left_comm, inverse, mul_one]⟩
  have poly := (actionCriterion hS (column Θ fun _ : Unit => (P : RowRing S) * (denominator S : RowRing S)⁻¹)
    (fun _ _ => regP) fun _ => 1).mp (by simpa using rat) ⟨Θ, Finset.mem_singleton_self Θ⟩
  obtain ⟨N, hN⟩ := mem_polynomialRows.mp poly
  have dvd : denominator S ∣ P := by
    refine ⟨N, MvPolynomial.coe_injective S K ?_⟩
    rw [MvPolynomial.coe_mul, hN]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, column]
    rw [mul_left_comm, inverse, mul_one]
  have top : Width.diffSpan P = ⊤ := by
    have unit : constantCoeff (denominator S) ≠ 0 := by rw [denominator_constant]; exact one_ne_zero
    rw [eq_top_iff, ← exponents_span, Width.diffSpan_eq_span unit, Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact Width.mem_diffSpan_of_dvd nz dvd unit hb
  rw [top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **Section 1, "Ordered factorizations"**: for `|S| ≥ 3` the limiting support of the symbol `1/(1 - ∑_{p ∈ S} X_p)` is the whole simplex, and none of the
support criteria of the article applies to it, whatever the seed `Θ`.
(1) The limiting support is the simplex.
(2) Theorem 9.2: no trace is finite.
(3) Theorem 6.3: there is no cover by regions `{x ≥ b_i}` of total cost less than one.
(4) Theorem 2.8: the condition on the support fails for every two primes `p`, `q`, every `c > 0`, `C ≥ 1` and all finite families of bases.
(5) Theorem A(1): the exponent differences of every operator `P` with `P(V) F = R` span more than two dimensions.
(6) Corollary 8.3: the exponent vectors of the denominator span more than two dimensions.
With `ordered_symbol` this is the sentence on `G_S`; with `solution_symbol`, for `S = {2, 3, 5}` and `Θ = z/(1 - z)`, the sentence on `F_{2,3,5}` in "What
remains open".
Uses: none. -/
theorem no_support_criterion (hS : PrimeSet S) (three : 3 ≤ S.card) (Θ : Option Label) :
    -- (1)
    limitingSupport (symbol S Θ) = Fam.simplex S ∧
    -- (2)
    (∀ p : ℕ, ¬ (trace (symbol S Θ) p).Finite) ∧
    -- (3)
    ¬ StrictCover (symbol S Θ) ∧
    -- (4)
    (∀ p q : S, p ≠ q → ¬ ∃ (c Γ : ℝ) (k : ℕ) (b : Fin k → ℕ), 0 < c ∧ 1 ≤ Γ ∧ (∀ i, 1 < b i) ∧
      ∀ s ∈ listSupport (symbol S Θ),
        (s : ℝ) / (((p : ℕ) : ℝ) ^ s.factorization p * ((q : ℕ) : ℝ) ^ s.factorization q) ≤ Γ ∨
        c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log ((p : ℕ) : ℝ) ∨
        ∃ (i : Fin k) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j) ∧
    -- (5)
    (∀ P : MvPolynomial S K, P ≠ 0 → AllowedRHS (applyOp S P (action hS (symbol S Θ ()))) →
      2 < Module.finrank ℚ (Width.diffSpan P)) ∧
    -- (6)
    2 < Module.finrank ℚ (Submodule.span ℚ (Width.vec '' ((denominator S).support : Set (S →₀ ℕ)))) := by
  refine ⟨limiting hS Θ, trace_infinite hS three Θ, no_strict_cover hS three Θ, ?_, fun P nz rhs => ?_, ?_⟩
  · rintro p q ne ⟨c, Γ, k, b, hc, hΓ, hb, cond⟩
    exact no_face hS three Θ ne hc hΓ b hb cond
  · rw [every_operator hS Θ nz rhs]
    omega
  · have unit : constantCoeff (denominator S) ≠ 0 := by rw [denominator_constant]; exact one_ne_zero
    rw [← Width.diffSpan_eq_span unit, exponents_span, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega

end
end CandidateI.Text.FullSimplex
