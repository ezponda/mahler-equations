import CandidateI.Principal
import CandidateI.FourExamples
import CandidateI.Trace.Cover

/-!
# Article I, Section 2: the paragraph after Corollary 2.3 (scalar equations)

* `no_primes`: "With no primes the equation is scalar multiplication, so every solution is rational."
* `two_directions`, `example_two_three_five`: "One or two primes in `P`, or any number of primes in two exponent directions, as in
  `1 - X_2 - X_3 X_5`, fall under Theorem A(1)."
* `finite_trace`: "The same equivalences hold at every contracting place of every nonzero algebraic `α` when the limiting support of `F` has a finite
  trace at some prime, by Theorem 9.2, since a nonzero class has rank one."
* `common_factors`: "Common factors must be cancelled before testing regularity; this matters only when `P(0) = 0`."

No external input is used. The equivalences for two exponent directions are `CandidateI.Places.scalarAtPlace`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial I4Contacto
open I4Descenso (Place evaluationField)
open I4Base.Operators (action)
open CandidateI CandidateI.Thin.Final
open CandidateI.Trace.Cover (three p2 p3 p5)
open scoped Classical

namespace CandidateI.Text.AfterScalar
noncomputable section

variable {S : Alphabet}

/-- **After Corollary 2.3**: "With no primes the equation is scalar multiplication, so every solution is rational." Over the empty set of primes the operator
`P` is a constant `c ≠ 0`, `P(V) f = c f`, and every `f` with `P(V) f = R` and `R ∈ K(z)` is rational. Uses: none. -/
theorem no_primes {P : MvPolynomial (∅ : Alphabet) K} (nz : P ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ P = C c ∧ ∀ f : Series, applyOp ∅ P f = c • f ∧ (applyOp ∅ P f ∈ rational → f ∈ rational) := by
  have none : IsEmpty (∅ : Alphabet) := ⟨fun p => Finset.notMem_empty _ p.2⟩
  have eq : P = C (P.coeff 0) := MvPolynomial.eq_C_of_isEmpty P
  have c0 : P.coeff 0 ≠ 0 := fun h => nz (by rw [eq, h, C_0])
  refine ⟨P.coeff 0, c0, eq, fun f => ?_⟩
  have act : applyOp ∅ P f = P.coeff 0 • f := by
    have supp : P.support = {0} := by
      ext a
      rw [mem_support_iff, Finset.mem_singleton, Subsingleton.elim a 0]
      exact ⟨fun _ => rfl, fun _ => c0⟩
    rw [applyOp, supp, Finset.sum_singleton]
    simp [index, Vone]
  refine ⟨act, fun h => ?_⟩
  rw [act] at h
  have e := rational.smul_mem (P.coeff 0)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ c0, one_smul] at e

/-- **After Corollary 2.3**: "One or two primes in `P`, or any number of primes in two exponent directions ... fall under Theorem A(1)." If only the variables
`X_p` and `X_q` occur in `P`, or if all exponent vectors of `P` lie in a space spanned by two vectors, then `dim L(P) ≤ 2`, the hypothesis of Theorem A(1).
Uses: none. -/
theorem two_directions (P : MvPolynomial S K)
    (h : (∃ p q : S, ∀ a ∈ P.support, ∀ l : S, a l ≠ 0 → l = p ∨ l = q) ∨
      ∃ x y : S → ℚ, ∀ a ∈ P.support, Width.vec a ∈ Submodule.span ℚ {x, y}) :
    Module.finrank ℚ (Width.diffSpan P) ≤ 2 := by
  rcases h with ⟨p, q, h⟩ | ⟨x, y, h⟩
  · refine (Submodule.finrank_mono (Width.diffSpan_le fun a ha => ?_)).trans
      (FourExamples.b_of_a (fun _ : Unit => P) ⟨p, q, fun _ => h⟩)
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨(), a, ha, rfl⟩)
  · refine FourExamples.finrank_le_two x y (Width.diffSpan_le fun a ha => ?_)
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
    exact h a ha

/-- **After Corollary 2.3**: the operator `1 - X_2 - X_3 X_5` involves three primes and falls under Theorem A(1). For every solution of
`F(z) - F(z^2) - F(z^{15}) = R(z)` with `F(0) = 0`, `R = ∑_Θ A_Θ(V) Θ`, at every contracting place of every nonzero algebraic `α`: `F(α) ∈ K` if and only if
`F ∈ K(z)`, if and only if `1 - X_2 - X_3 X_5` divides every `A_Θ`; and otherwise `F(α)` is transcendental. Uses: none. -/
theorem example_two_three_five {L : Labels} (A : L → MvPolynomial three K) {F : Series} (zero : PowerSeries.constantCoeff F = 0)
    (eq : F - V 2 F - V 15 F = expression three L A) {α : K} (nz : α ≠ 0) {E : Type} [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let P : MvPolynomial three K := 1 - X p2 - X p3 * X p5
    let y : evaluationField v := ∑' n, φ (PowerSeries.coeff n F) * φ α ^ n
    Module.finrank ℚ (Width.diffSpan P) ≤ 2 ∧ Absolute φ (φ α) F y ∧ ((∃ k : K, y = φ k) ↔ F ∈ rational) ∧
      (F ∈ rational ↔ ∀ Θ, P ∣ A Θ) ∧ (F ∉ rational → (let _ := φ.toAlgebra; Transcendental K y)) := by
  intro P y
  have dim : Module.finrank ℚ (Width.diffSpan P) ≤ 2 := by
    refine (Submodule.finrank_mono (Width.diffSpan_le fun a ha => ?_)).trans
      (FourExamples.ex1_b (σ := three) (K := K) p2 p3 p5)
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨(), a, ha, rfl⟩)
  have P0 : P ≠ 0 := fun h => by
    have e := congrArg constantCoeff h
    simp [P] at e
  have act : applyOp three P F = expression three L A := by
    have prod : (X p3 * X p5 : MvPolynomial three K) = monomial (Finsupp.single p3 1 + Finsupp.single p5 1) 1 :=
      FourExamples.XX p3 p5
    have ind : index three (Finsupp.single p3 1 + Finsupp.single p5 1) = 15 := by
      have h35 : p3 ≠ p5 := by simp
      rw [index, CandidateI.Trace.Cover.three_univ, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_singleton]
      simp [h35, h35.symm]
    rw [← eq, show P = 1 - X p2 - X p3 * X p5 from rfl, opSub, opSub, opOne, opVar, prod, opMonomial, ind]
  obtain ⟨abs, iff, div, trans⟩ := Places.scalarAtPlace CandidateI.Trace.Cover.three_prime P0 A zero act dim v φ nz lt
  exact ⟨dim, abs, iff, div, fun h => trans (mt div.mpr h)⟩

/-- **After Corollary 2.3**: "The same equivalences hold at every contracting place of every nonzero algebraic `α` when the limiting support of `F` has a
finite trace at some prime, by Theorem 9.2, since a nonzero class has rank one." Let `P(V) F = ∑_Θ A_Θ(V) Θ`, `F(0) = 0`. Then `F = F_B` for the symbol
`B_Θ = A_Θ/P`, and the limiting support of `F` is that of `B`. Uses: none. -/
theorem finite_trace (hS : PrimeSet S) {L : Labels} {P : MvPolynomial S K} (P0 : P ≠ 0) (A : L → MvPolynomial S K) {F : Series}
    (zero : PowerSeries.constantCoeff F = 0) (eq : applyOp S P F = expression S L A) :
    ∃ B : L → RowRing S, (∀ Θ, RegularOperator S (B Θ) ∧ (P : RowRing S) * B Θ = A Θ) ∧ F = action hS B ∧
      ∀ p : ℕ, p.Prime → (trace (fun _ : Unit => B) p).Finite →
        ∀ α : K, α ≠ 0 → ∀ (E : Type) [Field E] [NumberField E] (v : Place E) (φ : K →+* evaluationField v), ‖φ α‖ < 1 →
          let y : evaluationField v := ∑' n, φ (PowerSeries.coeff n F) * φ α ^ n
          Absolute φ (φ α) F y ∧ ((∃ k : K, y = φ k) ↔ F ∈ rational) ∧ (F ∈ rational ↔ ∀ Θ, P ∣ A Θ) ∧
            (F ∉ rational → (let _ := φ.toAlgebra; Transcendental K y)) := by
  obtain ⟨B, hB, act⟩ := (I4Base.PrimitiveSeeds.scalarForm hS P0 A F).mp ⟨zero, eq⟩
  refine ⟨B, hB, act, fun p hp fin α nz E _ _ v φ lt => ?_⟩
  intro y
  have reg : ∀ (_ : Unit) Θ, RegularOperator S (B Θ) := fun _ Θ => (hB Θ).1
  obtain ⟨x, abs, ⟨-, ker⟩, -⟩ :=
    CandidateI.Principal.theorem_9_2_ac hS (fun _ : Unit => B) reg p hp fin α nz E v φ lt
  have abs' : Absolute φ (φ α) F (x ()) := by
    have h := abs ()
    rwa [← act] at h
  have sum : y = x () := abs'.1.tsum_eq
  rw [← sum] at abs'
  have trans (h : F ∉ rational) : (let _ := φ.toAlgebra; Transcendental K y) := by
    intro _
    have li : LinearIndependent K (cl ∘ fun _ : Unit => action hS B) := by
      rw [← act]
      exact linearIndependent_unique_iff.mpr fun e => h ((Submodule.Quotient.mk_eq_zero rational).mp e)
    have bot := ker.trans ((congrArg Ideal.span (idealForms_eq hS (fun _ : Unit => B) reg α)).trans
      (Powers.span_generators_eq_bot α li))
    rw [sum]
    exact algebraicIndependent_unique_type_iff.mp (algebraicIndependent_iff_ker_eq_bot.mpr bot)
  refine ⟨abs', ⟨?_, ?_⟩, scalarRational hS P0 zero eq, trans⟩
  · rintro ⟨k, hk⟩
    by_contra h
    let _ : Algebra K (evaluationField v) := φ.toAlgebra
    have t : Transcendental K y := trans h
    rw [hk] at t
    exact t (isAlgebraic_algebraMap k)
  · intro h
    obtain ⟨k, hk⟩ := I4Descenso.Specialization.regularAt φ h abs'.1 abs'.2
    exact ⟨k, I4Descenso.Specialization.regularSum φ hk abs'.1 abs'.2⟩

/-- **After Corollary 2.3**: "Common factors must be cancelled before testing regularity; this matters only when `P(0) = 0`." If `P(0) ≠ 0`, every quotient `A/P` is
regular at the operator origin, cancelled or not. If `P(0) = 0` the test on the uncancelled quotient fails for some regular quotients: `X_p/(X_p (1 - X_q))` is
`1/(1 - X_q)`. Uses: none. -/
theorem common_factors :
    (∀ P A : MvPolynomial S K, constantCoeff P ≠ 0 → ∃ B : RowRing S, RegularOperator S B ∧ (P : RowRing S) * B = A) ∧
    ∀ p q : S, ∃ P A : MvPolynomial S K, constantCoeff P = 0 ∧ P = A * (1 - X q) ∧ A = X p ∧
      ∃ B : RowRing S, RegularOperator S B ∧ (P : RowRing S) * B = A ∧ ((1 - X q : MvPolynomial S K) : RowRing S) * B = 1 := by
  refine ⟨fun P A h => ?_, fun p q => ?_⟩
  · refine (I4Base.PrimitiveSeeds.regularQuotient_iff P A).mpr ⟨C (constantCoeff P)⁻¹ * P, ?_, ?_⟩
    · rw [map_mul, constantCoeff_C, inv_mul_cancel₀ h]
    · exact ⟨C (constantCoeff P)⁻¹ * A, by ring⟩
  · have one : constantCoeff (1 - X q : MvPolynomial S K) = 1 := by simp
    obtain ⟨B, reg, hB⟩ := (I4Base.PrimitiveSeeds.regularQuotient_iff (1 - X q : MvPolynomial S K) 1).mpr
      ⟨1 - X q, one, dvd_mul_right _ _⟩
    rw [MvPolynomial.coe_one] at hB
    refine ⟨X p * (1 - X q), X p, by simp, rfl, rfl, B, reg, ?_, hB⟩
    rw [MvPolynomial.coe_mul, mul_assoc, hB, mul_one]

end
end CandidateI.Text.AfterScalar
