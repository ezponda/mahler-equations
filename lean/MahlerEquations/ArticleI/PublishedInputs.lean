import MahlerEquations.ArticleI.Main
import MahlerEquations.ArticleI.ExternalInputs
import MahlerEquations.ArticleI.MinimalSums
import CandidateI.Sections.ShortRelationsInputs
import CandidateI.Sections.ContactPrintedInputs

/-!
# Article I: the theorems that use an external input, with that input as a hypothesis

`MahlerEquations/ArticleI/ExternalInputs.lean` states the two results that the article takes from the literature: input (a),
`EvertseCorollary`, and input (b), `LogarithmBound`. In `Main.lean` a theorem that uses one of them has the instance argument
`[ExternalInput.Evertse]` or `[ExternalInput.Logarithms]`. Here the same theorems have the printed statement as an ordinary
hypothesis `a` or `b`. `type_of% (@X S L I _ ⟨a⟩)` is the statement of `X` without the instance argument.

A theorem of `Main.lean` that does not appear here uses neither input, except `finite_trace_linear_bound`: there Lemma 3.3 is a
hypothesis, and this file gives the theorem from (a).
-/

set_option autoImplicit false

noncomputable section

namespace MahlerEquations.ArticleI

open _root_.ArticleI _root_.ArticleI.Manuscript I4Base I4Contacto I4Descenso MvPolynomial NumberField CandidateI
open I4Base.Operators (action)
open CandidateI.Thin.Final (listSupport limitingSupport trace haff idealForms)
open scoped Classical IntermediateField ComplexConjugate

/-! ## The theorems from the inputs -/

/-- **Theorem A** (`toc:rank`), from input (a) and input (b): the statement of `rank_preservation`. -/
theorem rank_preservation_of_inputs (a : EvertseCorollary) (b : LogarithmBound) :
    type_of% (@rank_preservation ⟨a⟩ ⟨b⟩) :=
  @rank_preservation ⟨a⟩ ⟨b⟩

/-- **Theorem 2.1 (b)** (`main`), from input (a): the statement of `symbols_values_of_pisot_salem`. -/
theorem symbols_values_of_pisot_salem_of_evertse (a : EvertseCorollary)
    {S : Alphabet} {L : Labels} {I : Type} [Fintype I] :
    type_of% (@symbols_values_of_pisot_salem S L I _ ⟨a⟩) :=
  @symbols_values_of_pisot_salem S L I _ ⟨a⟩

/-- **Theorem 2.1 (c)** (`main`), from input (a): the statement of `symbols_values_at_common_place`. -/
theorem symbols_values_at_common_place_of_evertse (a : EvertseCorollary) :
    type_of% (@symbols_values_at_common_place ⟨a⟩) :=
  @symbols_values_at_common_place ⟨a⟩

/-- **Theorem 6.3** (`paircones`), from input (a): the statement of `symbols_values_of_strict_cover`. -/
theorem symbols_values_of_strict_cover_of_evertse (a : EvertseCorollary)
    {S : Alphabet} {L : Labels} {I : Type} [Fintype I] :
    type_of% (@symbols_values_of_strict_cover S L I _ ⟨a⟩) :=
  @symbols_values_of_strict_cover S L I _ ⟨a⟩

/-- **Theorem 8.1** (`localbound`), from input (a): the statement of `lower_bound_of_strict_cover`. -/
theorem lower_bound_of_strict_cover_of_evertse (a : EvertseCorollary)
    {S : Alphabet} {L : Labels} {I : Type} [Fintype I] :
    type_of% (@lower_bound_of_strict_cover S L I _ ⟨a⟩) :=
  @lower_bound_of_strict_cover S L I _ ⟨a⟩

/-- **Theorem 14.1** (`sp:t`), from input (b): the statement of `polynomial_seed_values`. -/
theorem polynomial_seed_values_of_logarithms (b : LogarithmBound)
    {S : Alphabet} {I : Type} [Fintype I] :
    type_of% (@polynomial_seed_values S I _ ⟨b⟩) :=
  @polynomial_seed_values S I _ ⟨b⟩

/-- **Theorem 14.1** (`sp:t`), from input (b): the statement of `polynomial_seed_lower_bound`. -/
theorem polynomial_seed_lower_bound_of_logarithms (b : LogarithmBound)
    {S : Alphabet} {I : Type} [Fintype I] :
    type_of% (@polynomial_seed_lower_bound S I _ ⟨b⟩) :=
  @polynomial_seed_lower_bound S I _ ⟨b⟩

/-- **The series displayed after Theorem 14.1**, from input (b): the statement of `three_prime_series_transcendental`. -/
theorem three_prime_series_transcendental_of_logarithms (b : LogarithmBound) :
    type_of% (@three_prime_series_transcendental ⟨b⟩) :=
  @three_prime_series_transcendental ⟨b⟩

/-- **Corollary 14.4** (`sp:finite`), from input (b): the statement of `polynomial_seed_values_at_place`. -/
theorem polynomial_seed_values_at_place_of_logarithms (b : LogarithmBound)
    {S : Alphabet} {I : Type} [Fintype I] :
    type_of% (@polynomial_seed_values_at_place S I _ ⟨b⟩) :=
  @polynomial_seed_values_at_place S I _ ⟨b⟩

/-- **Corollary 14.4** (`sp:finite`), from input (b): the statement of `polynomial_seed_lower_bound_at_place`. -/
theorem polynomial_seed_lower_bound_at_place_of_logarithms (b : LogarithmBound)
    {S : Alphabet} {I : Type} [Fintype I] :
    type_of% (@polynomial_seed_lower_bound_at_place S I _ ⟨b⟩) :=
  @polynomial_seed_lower_bound_at_place S I _ ⟨b⟩

/-- **Corollary 17.3** (`singleorbit`), from input (a): the statement of `common_place_of_contracting_place`. -/
theorem common_place_of_contracting_place_of_evertse (a : EvertseCorollary) :
    type_of% (@common_place_of_contracting_place ⟨a⟩) :=
  @common_place_of_contracting_place ⟨a⟩

/-- **Theorem 9.2 (b)** (Finite trace of the limiting support; label `thin`), from input (a). The statement is that of `finite_trace_linear_bound`, with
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
    (Thin.Final.thin_of_ev (MinimalSums.statement_of_evertse (primitiveBandFiniteness_of_evertse a)) S hS L I B reg p hp finite_trace E v φ α nz lt _
      (Thin.Final.values_exist hS B reg φ lt)).2.1⟩

/-- **Lemma 9.7** (`thinnr`), from input (a): the statement of `short_relations`. -/
theorem short_relations_of_evertse (a : EvertseCorollary) {S : Finset ℕ} :
    type_of% (@CandidateI.Sections.lemma_9_7 ⟨a⟩ S) :=
  @CandidateI.Sections.lemma_9_7 ⟨a⟩ S

/-- **Lemma 14.3** (`sp:contact`), from input (b): the statement of `sparse_contact_printed`. -/
theorem sparse_contact_from_logarithms (b : LogarithmBound) {S : Alphabet} :
    type_of% (@CandidateI.Sections.lemma_14_3 S ⟨b⟩) :=
  @CandidateI.Sections.lemma_14_3 S ⟨b⟩

/-- **Theorem A (2)** (`toc:rank`), from input (a): the statement of `rank_preservation_case_two`. -/
theorem rank_preservation_case_two_of_evertse (a : EvertseCorollary) :
    type_of% (@rank_preservation_case_two ⟨a⟩) :=
  @rank_preservation_case_two ⟨a⟩

/-- **Theorem A (3)** (`toc:rank`), from input (b): the statement of `rank_preservation_case_three`. -/
theorem rank_preservation_case_three_of_logarithms (b : LogarithmBound) :
    type_of% (@rank_preservation_case_three ⟨b⟩) :=
  @rank_preservation_case_three ⟨b⟩

/-- **Corollary 1.3** (`infiniteprimes`), from input (a) and input (b): the statement of `infinite_prime_sets`. -/
theorem infinite_prime_sets_of_inputs (a : EvertseCorollary) (b : LogarithmBound) :
    type_of% (@infinite_prime_sets ⟨a⟩ ⟨b⟩) :=
  @infinite_prime_sets ⟨a⟩ ⟨b⟩

/-- **Theorem 9.2** (`thin`), from input (a): the statement of `finite_trace_three_assertions`. -/
theorem finite_trace_three_assertions_of_evertse (a : EvertseCorollary) :
    type_of% (@finite_trace_three_assertions ⟨a⟩) :=
  @finite_trace_three_assertions ⟨a⟩

/-- **Theorem 10.1** (`descent`), from input (a): the statement of `band_independence_at_place`. -/
theorem band_independence_at_place_of_evertse (a : EvertseCorollary) :
    type_of% (@band_independence_at_place ⟨a⟩) :=
  @band_independence_at_place ⟨a⟩

end MahlerEquations.ArticleI
