import MahlerEquations.ArticleI.Main
import trust.PrincipalInputs
import trust.PrintedB
import trust.Thin92Provider

/-!
# Article I: the theorems that use an external input, from the published statements

Section 3 of the article takes two results from the literature:

* `EvertseCorollary`, input (a): J.-H. Evertse, *On sums of S-units and linear recurrences*, Corollary 1, for tuples of
  rational integers;
* `LogarithmBound`, input (b): the lower bound for a nonzero integral combination of logarithms of primes.

They are stated below as printed. The theorems of `MahlerEquations/ArticleI/Main.lean` that use them have no hypothesis, because
this project includes Lean proofs, by other authors, of a subspace theorem and of Matveev's bound. Here the same theorems
are proved **with (a) or (b) as a hypothesis and without those third-party proofs**: a reader who accepts the two published results
need not trust the imported developments. `type_of% @X` is the statement of `X`.

A theorem of `Main.lean` that does not appear here uses neither input, except `finite_trace_linear_bound`: there Lemma 3.3 is a
hypothesis, and this file gives the theorem from (a) and without hypotheses.
-/

set_option autoImplicit false

noncomputable section

namespace MahlerEquations.ArticleI

open _root_.ArticleI _root_.ArticleI.Manuscript I4Base I4Contacto I4Descenso MvPolynomial NumberField CandidateI
open I4Base.Operators (action)
open CandidateI.Thin.Final (listSupport limitingSupport trace haff idealForms)
open scoped Classical IntermediateField ComplexConjugate

/-! ## The two inputs, as printed -/

/-- **Input (a)** (Section 3; Evertse). For `n ≥ 1`, a finite set `S` of primes and `0 < ε < 1`, there are only finitely many
tuples `(z_0, …, z_n)` of nonzero integers with greatest common divisor `1`, with `z_0 + ⋯ + z_n = 0`, without vanishing nonempty proper
subsum, and with `∏_i (|z_i| ∏_{p ∈ S} |z_i|_p) ≤ (max_i |z_i|)^{1-ε}`. -/
def EvertseCorollary : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ ε : ℝ, 0 < ε → ε < 1 →
    Set.Finite {z : Fin (n + 1) → ℤ | (∀ i, z i ≠ 0) ∧ (∀ k : ℕ, (∀ i, (k : ℤ) ∣ z i) → k = 1) ∧ ∑ i, z i = 0 ∧
      (∀ U : Finset (Fin (n + 1)), U.Nonempty → U ≠ Finset.univ → ∑ i ∈ U, z i ≠ 0) ∧
      ((∏ i, (|(z i : ℚ)| * ∏ p ∈ S, padicNorm p (z i)) : ℚ) : ℝ) ≤
        ((Finset.univ.sup fun i => (z i).natAbs : ℕ) : ℝ) ^ (1 - ε)}

/-- **Input (b)** (Section 3; linear forms in logarithms). For distinct primes `p_1, …, p_k` there is `C` such that
`|∑ b_i log p_i| ≥ B^{-C}` whenever this sum is nonzero, `b_i ∈ ℤ`, `|b_i| ≤ B` and `B ≥ 2`. -/
def LogarithmBound : Prop :=
  ∀ {k : ℕ} (p : Fin k → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ∃ C : ℝ, ∀ (b : Fin k → ℤ) (B : ℝ), 2 ≤ B → (∀ i, |(b i : ℝ)| ≤ B) →
      (∑ i, (b i : ℝ) * Real.log (p i)) ≠ 0 →
      B ^ (-C) ≤ |∑ i, (b i : ℝ) * Real.log (p i)|

/-- The form of input (a) that the development uses is the printed one. -/
theorem evertseCorollary_iff : EvertseCorollary ↔ CandidateTrust.EvertseInterface := by
  have key (n : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (θ : ℝ) :
      {z : Fin n → ℤ | (∀ i, z i ≠ 0) ∧ (∀ k : ℕ, (∀ i, (k : ℤ) ∣ z i) → k = 1) ∧ ∑ i, z i = 0 ∧
        (∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ → ∑ i ∈ U, z i ≠ 0) ∧
        ((∏ i, (|(z i : ℚ)| * ∏ p ∈ S, padicNorm p (z i)) : ℚ) : ℝ) ≤
          ((Finset.univ.sup fun i => (z i).natAbs : ℕ) : ℝ) ^ θ} ∩ {z | (Finset.univ : Finset (Fin n)).Nonempty} =
      {z : Fin n → ℤ | (∀ i, z i ≠ 0) ∧ MinimalZeroBlock z Finset.univ ∧
        (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
        ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) ≤ (minimalTupleHeight z : ℝ) ^ θ} := by
    ext z
    have mass (hz : ∀ i, z i ≠ 0) : ((∏ i, (|(z i : ℚ)| * ∏ p ∈ S, padicNorm p (z i)) : ℚ) : ℝ) =
        ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) := by
      have e : (∏ i, (|(z i : ℚ)| * ∏ p ∈ S, padicNorm p (z i)) : ℚ) =
          ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℚ) := by
        rw [Nat.cast_prod]
        exact Finset.prod_congr rfl fun i _ => CandidateTrust.MinimalSums.bS_eq S hS (z i) (hz i)
      rw [e, Rat.cast_natCast]
    constructor
    · rintro ⟨⟨hz, hk, hs, hU, hm⟩, ne⟩
      exact ⟨hz, ⟨ne, hs, fun U hU' hn => hU U hn hU'.ne⟩, fun k h => hk k fun i => Int.natCast_dvd.mpr (h i), mass hz ▸ hm⟩
    · rintro ⟨hz, ⟨ne, hs, hU⟩, hk, hm⟩
      exact ⟨⟨hz, fun k h => hk k fun i => Int.natCast_dvd.mp (h i), hs,
        fun U hn hU' => hU U (Finset.ssubset_univ_iff.mpr hU') hn, (mass hz).symm ▸ hm⟩, ne⟩
  constructor
  · intro h S hS n θ h0 h1
    rw [← key n S hS θ]
    rcases n with _ | _ | n
    · exact Set.toFinite _
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro z ⟨⟨hz, -, hs, -⟩, -⟩
      exact absurd (by simpa using hs) (hz 0)
    · have := h (n + 1) (Nat.le_add_left 1 n) S hS (1 - θ) (by linarith) (by linarith)
      rw [sub_sub_cancel] at this
      exact this.inter_of_left _
  · intro h n _ S hS ε h0 h1
    have := h S hS (n + 1) (1 - ε) (by linarith) (by linarith)
    rw [← key (n + 1) S hS (1 - ε)] at this
    exact this.subset fun z hz => ⟨hz, Finset.univ_nonempty⟩

/-- The form of input (b) that the development uses is equivalent to the printed one. -/
theorem logarithmBound_iff : LogarithmBound ↔ CandidateTrust.BakerInterface :=
  CandidateTrust.PrintedB.baker_iff_printedInputB.symm

/-! ## The theorems from the inputs -/

/-- **Theorem A** (`toc:rank`), from input (a) and input (b): the statement of `rank_preservation`. -/
theorem rank_preservation_of_inputs (a : EvertseCorollary) (b : LogarithmBound) :
    type_of% @rank_preservation :=
  CandidateTrust.PrincipalInputs.theorem_A_of_inputs (evertseCorollary_iff.mp a) (logarithmBound_iff.mp b)

/-- **Theorem 2.1 (b)** (`main`), from input (a): the statement of `symbols_values_of_pisot_salem`. -/
theorem symbols_values_of_pisot_salem_of_evertse (a : EvertseCorollary) :
    type_of% @symbols_values_of_pisot_salem :=
  CandidateTrust.PrincipalInputs.theorem_2_1_b_of_inputs (evertseCorollary_iff.mp a)

/-- **Theorem 2.1 (c)** (`main`), from input (a): the statement of `symbols_values_at_common_place`. -/
theorem symbols_values_at_common_place_of_evertse (a : EvertseCorollary) :
    type_of% @symbols_values_at_common_place :=
  CandidateTrust.PrincipalInputs.theorem_2_1_c_of_inputs (evertseCorollary_iff.mp a)

/-- **Theorem 6.3** (`paircones`), from input (a): the statement of `symbols_values_of_strict_cover`. -/
theorem symbols_values_of_strict_cover_of_evertse (a : EvertseCorollary) :
    type_of% @symbols_values_of_strict_cover :=
  CandidateTrust.PrincipalInputs.theorem_6_3_of_inputs (evertseCorollary_iff.mp a)

/-- **Theorem 8.1** (`localbound`), from input (a): the statement of `lower_bound_of_strict_cover`. -/
theorem lower_bound_of_strict_cover_of_evertse (a : EvertseCorollary) :
    type_of% @lower_bound_of_strict_cover :=
  CandidateTrust.PrincipalInputs.theorem_8_1_cover_of_inputs (evertseCorollary_iff.mp a)

/-- **Theorem 14.1** (`sp:t`), from input (b): the statement of `polynomial_seed_values`. -/
theorem polynomial_seed_values_of_logarithms (b : LogarithmBound) :
    type_of% @polynomial_seed_values :=
  CandidateTrust.PrincipalInputs.theorem_14_1_of_inputs (logarithmBound_iff.mp b)

/-- **Theorem 14.1** (`sp:t`), from input (b): the statement of `polynomial_seed_lower_bound`. -/
theorem polynomial_seed_lower_bound_of_logarithms (b : LogarithmBound) :
    type_of% @polynomial_seed_lower_bound :=
  CandidateTrust.PrincipalInputs.theorem_14_1_measure_of_inputs (logarithmBound_iff.mp b)

/-- **Section 14** (`sp:t`), from input (b): the statement of `three_prime_series_transcendental`. -/
theorem three_prime_series_transcendental_of_logarithms (b : LogarithmBound) :
    type_of% @three_prime_series_transcendental :=
  CandidateTrust.PrincipalInputs.series_after_14_1_of_inputs (logarithmBound_iff.mp b)

/-- **Corollary 14.4** (`sp:finite`), from input (b): the statement of `polynomial_seed_values_at_place`. -/
theorem polynomial_seed_values_at_place_of_logarithms (b : LogarithmBound) :
    type_of% @polynomial_seed_values_at_place :=
  CandidateTrust.PrincipalInputs.corollary_14_4_of_inputs (logarithmBound_iff.mp b)

/-- **Corollary 14.4** (`sp:finite`), from input (b): the statement of `polynomial_seed_lower_bound_at_place`. -/
theorem polynomial_seed_lower_bound_at_place_of_logarithms (b : LogarithmBound) :
    type_of% @polynomial_seed_lower_bound_at_place :=
  CandidateTrust.PrincipalInputs.corollary_14_4_measure_of_inputs (logarithmBound_iff.mp b)

/-- **Corollary 17.3** (`singleorbit`), from input (a): the statement of `common_place_of_contracting_place`. -/
theorem common_place_of_contracting_place_of_evertse (a : EvertseCorollary) :
    type_of% @common_place_of_contracting_place :=
  CandidateTrust.PrincipalInputs.corollary_17_3_of_inputs (evertseCorollary_iff.mp a)

/-- **Theorem 9.2 (b)** (Finite trace; label `thin`), from input (a). The statement is that of `finite_trace_linear_bound`, with
input (a) in place of Lemma 3.3. -/
theorem finite_trace_linear_bound_of_evertse (a : EvertseCorollary)
    {S : Alphabet} {L : Labels} {I : Type} [Fintype I]
    (hS : PrimeSet S) (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (p : ℕ) (hp : p.Prime) (finite_trace : (trace B p).Finite)
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ α) (action hS (B i)) (y i)) ∧
      ∀ u : ℕ, 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
        ∃ C : ℝ, ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
          MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (idealForms B α) →
          eval₂Hom (φ.comp (algebraMap E₀ K)) y R ≠ 0 ∧
          Real.posLog ‖eval₂Hom (φ.comp (algebraMap E₀ K)) y R‖⁻¹ ≤ C * (1 + haff R) :=
  ⟨_, Thin.Final.values_exist hS B reg φ lt,
    (CandidateTrust.Thin92.thin_of_evertse (evertseCorollary_iff.mp a) S hS L I B reg p hp finite_trace E v φ α nz lt _
      (Thin.Final.values_exist hS B reg φ lt)).2.1⟩

/-- **Theorem 9.2 (b)** (Finite trace; label `thin`), without hypotheses. It uses the third-party proof of the subspace theorem. -/
theorem finite_trace_linear_bound_unconditional
    {S : Alphabet} {L : Labels} {I : Type} [Fintype I]
    (hS : PrimeSet S) (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (p : ℕ) (hp : p.Prime) (finite_trace : (trace B p).Finite)
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ α) (action hS (B i)) (y i)) ∧
      ∀ u : ℕ, 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
        ∃ C : ℝ, ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
          MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (idealForms B α) →
          eval₂Hom (φ.comp (algebraMap E₀ K)) y R ≠ 0 ∧
          Real.posLog ‖eval₂Hom (φ.comp (algebraMap E₀ K)) y R‖⁻¹ ≤ C * (1 + haff R) :=
  ⟨_, Thin.Final.values_exist hS B reg φ lt,
    (CandidateTrust.Thin92Provider.thin_provider S hS L I B reg p hp finite_trace E v φ α nz lt _
      (Thin.Final.values_exist hS B reg φ lt)).2.1⟩

end MahlerEquations.ArticleI
