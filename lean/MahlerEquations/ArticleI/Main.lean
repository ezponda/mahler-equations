import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Principal
import CandidateI.Direct

/-!
# The principal theorems of Article I, in one file

Each theorem below restates a result of the article, with its number, name and label, in the
order of the article: abstract, introduction, then by number. The proofs only call the development.
To check a statement, compare it with the PDF; the proofs need not be read. In the comments of each
theorem:

* "Uses:" names the published input that the statement has as an argument: input (a), Evertse's
  theorem, or input (b), linear forms in logarithms (both in Section 3), or none.
* "Difference:" marks each point where the formal statement is not literally the printed one.

**External inputs.** Input (a) is the instance argument `[ExternalInput.Evertse]`, and input (b) is `[ExternalInput.Logarithms]`
(`MahlerEquations/ArticleI/ExternalInputs.lean`: two classes whose only field is the published statement). A theorem without these
arguments uses neither. `PublishedInputs.lean`, in the same folder, gives the same theorems with the published statement as an ordinary
hypothesis.

**Theorem 9.2.** `finite_trace_three_assertions` has (a), (b) and (c) from input (a). Only (b) needs the input: `finite_trace_values_and_bound` has
(a) and (c) without it, and `finite_trace_linear_bound` has (b) from Lemma 3.3, as an ordinary hypothesis.

**Conductors.** Three theorems assume that `S` contains the primes of the conductors of the seeds: the two on strict covers, with the hypothesis
`conductors`, and `band_independence_at_place`, where it is a field of `Data`, as Section 10 asks. No other theorem on symbols assumes it.

These results are in `Results.lean`: the measure of Theorem 10.1, Theorem 13.4, Corollary 8.3, Section 16, the second assertion of Corollary 17.3,
and the lemmas, propositions and corollaries that are not in the next list.

## The statements

* `opening_series_relations`: Abstract, first paragraph.
* `smooth_exponent_series_transcendental`: Section 1.3, transcendence of `∑ (2/3)^{2^a 3^b}`.
* `functional_rank_eq_class_rank`: Section 1, "Functional rank", every finite list in `𝓕`.
* `rank_preservation`: Theorem A (`toc:rank`), the three cases in one statement.
* `rank_preservation_case_one`, `rank_preservation_case_two`, `rank_preservation_case_three`: Theorem A (1), (2) and (3),
  each with the input of that case only.
* `valuation_weights_rank_and_ideal`: Theorem B (`valrank`).
* `valuation_polynomials_rank`, `valuation_monomials_algebraicIndependent`: Corollary 1.1 (`valuation`).
* `smooth_lambert_sums_algebraicIndependent`, `smooth_lambert_sums_one_half`: Corollary 1.2 (`smoothlambert`).
* `infinite_prime_sets`: Corollary 1.3 (`infiniteprimes`).
* `infinite_lambert_subsums`: Abstract, fourth paragraph, continuum many independent sums.
* `exists_symbols`: Lemma 3.1 (`seed`), existence, for a list: every finite list in `𝓕` is a list
  `F_{B_i}`. (Uniqueness: `I4Base.PrimitiveSeeds.action_injective`.)
* `symbols_functional_rank`, `symbols_values_of_pisot_salem`, `symbols_values_at_common_place`: Theorem 2.1 (a), (b), (c) (`main`).
* `symbols_values_of_two_prime_faces`: Theorem 2.8 (`face`).
* `zero_estimate_of_fixed_list`: Theorem 5.1 (`fixedorder`).
* `symbols_values_of_strict_cover`: Theorem 6.3 (`paircones`).
* `lower_bound_of_strict_cover`, `lower_bound_of_two_prime_faces`: Theorem 8.1 (`localbound`), its two cases.
* `lower_bound_of_common_prime`: Section 8, the bound with one common prime (`commonprime`).
* `rank_preservation_of_finite_trace`: Theorem 9.2 as stated in the introduction, for `f_i ∈ 𝓕`.
* `finite_trace_values_and_bound`, `finite_trace_linear_bound`: Theorem 9.2 (`thin`), (a) and (c), and (b) from Lemma 3.3.
* `finite_trace_three_assertions`: Theorem 9.2 (`thin`), (a), (b) and (c).
* `band_independence_at_place`: Theorem 10.1 (`descent`), first assertion.
* `polynomial_seed_values`, `polynomial_seed_lower_bound`: Theorem 14.1 (`sp:t`), values and lower bound.
* `three_prime_series_transcendental`: the series displayed after Theorem 14.1.
* `polynomial_seed_values_at_place`, `polynomial_seed_lower_bound_at_place`: Corollary 14.4 (`sp:finite`), values and lower bound.
* `valuation_weights_at_place`: Corollary 15.4 (`valfinite`), Theorem B at a contracting place.
* `common_place_of_contracting_place`: Corollary 17.3 (`singleorbit`), first assertion.

## How to read the statements

`α`, `β` are elements of `K`, `B` is a list of symbols, `t` is the size of the finite type `I`.
* `aeval y P` is `P(y)`; `RingHom.ker (aeval y)` is the ideal of all relations over `K` among the
  `y_i`.
* `IntermediateField.adjoin K (Set.range y)` is `K(y_1, …, y_t)`, and `Algebra.trdeg K` its
  transcendence degree over `K`.
* `let _ := φ.toAlgebra` makes the target of `φ` a `K`-algebra through `φ`; after it, the two items
  above are read in that target.
* `Submodule.span K (Set.range v)` is the span of `v_1, …, v_t`, `Module.finrank` its dimension.
* `∀ᶠ T in Filter.atTop, P T`: `P T` holds for every sufficiently large `T`.
* `s.factorization p` is `ν_p(s)`. `Real.posLog` is `log⁺`. `(n : Cardinal)` is the number `n`.
* `(∑ i, C (c i) * X i) - C k` is the affine form `∑ c_i Y_i - k`.
* `Transcendental K x`, `AlgebraicIndependent K x`: `x` is transcendental over `K`; the family `x`
  is algebraically independent over `K`.
* `∑' n, u n` is the sum of the series, and `0` by convention if it does not converge. `Summable u`
  says that it converges for every order of the terms; in `ℂ` this is absolute convergence. `HasSum
  u s` says that it converges in this sense and that its sum is `s`.
* `eval₂Hom f y R` is `R(y)`, with the coefficients of `R` sent by the ring map `f`.
  `MvPolynomial.map f R` is `R` with each coefficient replaced by its image under `f`.
* `R.support.sup fun m => (R.coeff m).natAbs` is `‖R‖_∞`, the largest absolute value of a
  coefficient.
* `W.mkQ x` is the class of `x` in the quotient by the subspace `W`; `⨆ i, W i` is the sum of the
  subspaces `W i`.
* `S →₀ ℕ` is the set of exponent vectors `a ∈ ℕ^S`. `MvPowerSeries.coeff a B` is `[X^a] B`, and
  `PowerSeries.coeff n f` is `[z^n] f`. `PowerSeries.order` is `ord_0`, with value `∞` at `0`.
* `Option I` is `I` with one more element, `none`; `o.elim x g` is `x` for `o = none` and `g i` for
  `o = some i`.
* `IsConjRoot ℚ x z`: `z` is a conjugate of `x` over `ℚ`. `𝓞 E`: the ring of integers of `E`.

## Glossary

Paths are relative to `development/`. The number after a file is the line of the definition.

Series and equations.
* `K`: the algebraic closure of `ℚ` in `ℂ`; `embed` is its inclusion in `ℂ`
  (`article-one-base/Exact/Targets.lean` 9).
* `Series`: `K[[z]]` (`article-one-base/Exact/Targets.lean` 10).
* `Alphabet`: a finite set `S` of natural numbers; `PrimeSet S`: its elements are primes
  (`article-one-base/Exact/Targets.lean` 30).
* `index S a`: the dilation `s(a) = ∏ p^{a_p}` (`article-one-base/Exact/Targets.lean` 32).
* `V d f`: `f(z^d)` (`article-one-base/Exact/Targets.lean` 34).
* `applyOp S P f`: `P((V_p)_{p ∈ S}) f` (`article-one-base/Exact/Targets.lean` 37).
* `AllowedRHS R`: `R` is a rational function, `R(0) = 0`, and its finite poles are roots of unity
  (`article-one-base/Exact/Targets.lean` 27).
* `cl f`: the class `[f]`, in `K[[z]]` modulo the power series that are rational functions
  (`article-one-base/Exact/Targets.lean` 59).
* `RegularValue f α k`: `f` is a rational function without pole at `0` or `α`, and `f(α) = k`
  (`article-one-base/Exact/Targets.lean` 66).
* `R1.functionalDegree f`: the transcendence degree of `K(z)(f_1, …, f_t)` over `K(z)`
  (`article-one-base/FunctionalRankR1.lean` 71).
* `widen h P`: `P` as a polynomial in the variables of a larger set of primes
  (`article-one-base/Exact/Operators.lean` 46).
* `Width.diffSpan P`: `L(P)`, the `ℚ`-span of the differences `a - b` of exponents of `P`
  (`extensions/CandidateI/Width.lean` 209).

Places and values.
* `Place E`: an infinite or finite place of the number field `E`
  (`article-one/ArticleOne/I4DescensoChart.lean` 8).
* `evaluationField v`: `ℂ`, or the completion of the algebraic closure of `E_v`. At a finite place
  the absolute value is Mathlib's, the one of the paper to a fixed power, at least 1. So `|α|_v < 1`
  means the same for both, and a lower bound below implies the one of the paper with the same
  constants (`finite_place_normalization`)
  (`article-one/ArticleOne/I4DescensoAllPlaces.lean` 12).
* `Absolute φ (φ α) f y`: `∑ φ([z^n] f) φ(α)^n` converges absolutely and its sum is `y`; that is,
  `y = f(α)` in the embedding `φ` (`article-one/ArticleOne/I4ContactoEval.lean` 9).
* `PlaceRealization F`: for each place `v` of `F` an isometric embedding `inclusion v` of the
  completion `F_v` in `evaluationField v` (`article-one/ArticleOne/I4DescensoAllPlaces.lean` 51).
* `completionEmbedding v`: `F → F_v`; at an infinite place the target is `ℂ`
  (`article-one/ArticleOne/I4DescensoCompletion.lean` 16).
* `haff R`: `h_aff(R)`, the absolute logarithmic height of the coefficients of `R` and `1`
  (`extensions/CandidateI/Thin/FinalStatement.lean` 136).
* `I4Dispersa.Printed.coefficientHouse A`: the largest modulus of a coefficient of `A` under any
  embedding of the field in `ℂ` (`article-one/ArticleOne/I4DispersaHouseMeasure.lean` 38).

Symbols (Section 2).
* `RowRing S`: `K[[X_p : p ∈ S]]` (`article-one-base/Exact/Rows.lean` 9).
* `RegularOperator S B`: `B = N/D` with polynomials `N`, `D` and `D(0) = 1`, that is, `B ∈ 𝓡`
  (`article-one-base/BandStatements.lean` 10).
* `Labels`: a finite set of seeds: `none` is `ι`, and `some h` is `Θ_{k,χ}` with `k = h.weight`
  and `χ = h.χ`, primitive of conductor `h.level` (`article-one-base/Exact/NormalForm.lean` 9).
* `action hS B`: `F_B` for a symbol `B = (B_Θ)`, `Θ ∈ L` (`article-one/ArticleOne/I4BaseOperators.lean` 9). The
  definition is indirect; `PrincipalFamily.action_coefficients` proves the printed formula:
  `[z^n] F_B = ∑_{Θ, a} [X^a]B_Θ · [z^n] Θ(z^{s(a)})`, a finite sum for each `n`.
* `expression S L A`: `F_A` for a vector `A` of polynomials, a finite sum of rational functions
  (`article-one-base/Exact/NormalForm.lean` 11).
* `Operators.polynomialRows S`: the polynomials, as a subspace of `K[[X]]`
  (`article-one/ArticleOne/I4BaseOperators.lean` 53).
* `Operators.symbolClass B`: the class `[B]` in `𝓠_S` (`article-one/ArticleOne/I4BaseOperators.lean` 71).
* `Operators.classRank B`: `dim_K ⟨[B_1], …, [B_t]⟩` in `𝓠_S`
  (`article-one/ArticleOne/I4BaseOperators.lean` 111).
* `idealForms B α`: the affine forms `∑ c_i Z_i - F_C(α)` with `C = ∑ c_i B_i` a vector of
  polynomials (`extensions/CandidateI/Thin/FinalStatement.lean` 109).
* `listSupport B`: the supported dilations: `s(a)` with `[X^a] B_{i,Θ} ≠ 0` for some `i`, `Θ`
  (`extensions/CandidateI/Thin/FinalStatement.lean` 57).
* `limitingSupport B`: `Λ`, the limit points of `x(s) = (ν_p(s) log p / log s)_p` as `s → ∞` in
  the support (`limitingSupport_eq`) (`extensions/CandidateI/Thin/FinalStatement.lean` 49).
* `trace B p`: `Λ_p = Λ ∩ {x_p = 0}`, and `Λ` if `p ∉ S`
  (`extensions/CandidateI/Thin/FinalStatement.lean` 53).
* `sumsAtMost N d`: the sums of at most `d` elements of `N`, with repetitions
  (`article-one/ArticleOne/I4ContactoDense.lean` 11).
* `Functional.formalMap`: `K[[z]] → E((z))` (`article-one/ArticleOne/I4BaseCoeffExtension.lean` 200).
* `CoeffExtension.rationalLaurent`: `E(z) → E((z))` (`article-one/ArticleOne/I4BaseCoeffExtension.lean` 137).
* `Functional.constMap`: `K → E(z)`, the constants (`article-one/ArticleOne/I4BaseCoeffExtension.lean` 189).

Band condition (Section 10), `extensions/CandidateI/AnyBasis/Descent.lean`.
* `AnyBasis.Bases`: an integral basis of the functions on the units modulo each conductor, as in the article (61). One exists for every
  conductor: `nonempty_integralBasis` (54).
* `AnyBasis.Data bases S I`: for each `i` a type and rational weights `c_i(s)`; the primes of the conductors are in `S` (82).
* `Data.series A i`: `F_i(z) = ∑_{s ∈ M_S} c_i(s) Θ_i(z^s)` (90).
* `Data.Bounded A p`: for `s ≤ X` the weights and a common denominator are at most `(X + 2)^p` (98).
* `Data.Spans A T U`: for each type, the rows `(c_i(s))_i` with `s ∈ M_S`, `T ≤ log s ≤ U`, span the whole space (104).

Infinite sets of primes (Corollary 1.3), `extensions/CandidateI/InfinitePrimes/`.
* `Large P`: `P` is a set of primes, `∑_{p ∈ P} 1/p = ∞`, and its upper density relative to the primes is one
  (`extensions/CandidateI/InfinitePrimes/Reserve.lean` 15).
* `Index P`: the nonempty sets `S` of primes, finite or infinite, with `S \ P` finite
  (`extensions/CandidateI/InfinitePrimes/Selection.lean` 21).
* `count b S n`: the coefficient of `z^n` in `G_S` (`b = false`) or in `T_S` (`b = true`)
  (`extensions/CandidateI/InfinitePrimes/Counts.lean` 14).
* `value z b S`: the sum of `count b S n · z^n`, that is, `G_S(z)` or `T_S(z)`
  (`extensions/CandidateI/InfinitePrimes/Counts.lean` 127).
* `Separate P φ z b`, `Joint P φ z`: the values of one family, or of the two together, are algebraically independent over `K`
  (`extensions/CandidateI/InfinitePrimes/Places.lean` 55).
* `Smooth S d`: `d ∈ M_S`, that is, `d ≥ 1` and all its prime divisors are in `S`
  (`extensions/CandidateI/InfinitePrimes/Lambert.lean` 10).
* `PisotSalem α e`: the condition (PS) of the article at `α` for the exponent `e`
  (`extensions/CandidateI/Printed/Mark.lean` 28).

Valuation weights (Section 1).
* `I6B.Bases S`: the elements of `S` are pairwise coprime integers `≥ 2` (`article-one/ArticleOne/BWeights.lean`
  8).
* `I6B.Weight S M b D`: a weight (W): polynomials `A_{r,τ}` of degree at most `D`, `M, b ≥ 1`
  (`article-one/ArticleOne/BWeights.lean` 12).
* `a.seq n`: `a(n) = A_{n mod M, ν(n) mod b}(ν(n))` for `n ≥ 1`, and `0` for `n = 0`;
  `ν_g(n)` is the largest `j` with `g^j ∣ n`
  (`article-one/ArticleOne/BWeights.lean` 20).
* `I6B.Periodic u`: `u(n)`, `n ≥ 1`, is periodic; `I6B.periods` is the space of these sequences
  (`article-one/ArticleOne/BWeights.lean` 69).
* `I6B.complexDegree f`: the transcendence degree of `ℂ(z)(f_1, …, f_t)` over `ℂ(z)`
  (`article-one/ArticleOne/BRank.lean` 47).
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto I4Descenso MvPolynomial NumberField
open I4Base.Operators (action)
open CandidateI.PrincipalNotation
open CandidateI.Thin.Final (listSupport limitingSupport trace haff idealForms)
open CandidateI.InfinitePrimes (Large Index Separate Joint Smooth)
open CandidateI.Printed (PisotSalem)
open scoped Classical IntermediateField ComplexConjugate

namespace MahlerEquations.ArticleI
noncomputable section

/-! ## The abstract and a value of the introduction -/

section Opening

/-- **Abstract, first paragraph.** `G(0) = 0` and `G(z) = z + G(z²) + G(z³)`. For every nonzero
algebraic `α` in the open unit disc, any two of `G(α)`, `G(α²)`, `G(α³)` are algebraically
independent, and the equation generates all relations among the three values: `X 0`, `X 1`, `X 2`
stand for `G(α)`, `G(α²)`, `G(α³)`. The equation is the one of formula (1) of the introduction.
Uses: none. -/
theorem opening_series_relations :
    -- the series exists, and it is unique
    (∃! G : Series, PowerSeries.constantCoeff G = 0 ∧ G = PowerSeries.X + V 2 G + V 3 G) ∧
    ∀ G : Series, PowerSeries.constantCoeff G = 0 → G = PowerSeries.X + V 2 G + V 3 G →
      -- it converges absolutely in the open unit disc
      (∀ w : ℂ, ‖w‖ < 1 → Summable fun n => ‖embed (PowerSeries.coeff n G) * w ^ n‖) ∧
      ∀ α : K, α ≠ 0 → ‖embed α‖ < 1 →
        let g : ℂ → ℂ := fun w => ∑' n, embed (PowerSeries.coeff n G) * w ^ n
        let y : Fin 3 → ℂ := ![g (embed α), g (embed α ^ 2), g (embed α ^ 3)]
        AlgebraicIndependent K ![y 0, y 1] ∧ AlgebraicIndependent K ![y 0, y 2] ∧
          AlgebraicIndependent K ![y 1, y 2] ∧
          RingHom.ker (aeval y : MvPolynomial (Fin 3) K →ₐ[K] ℂ).toRingHom =
            Ideal.span {X 0 - X 1 - X 2 - C α} :=
  CandidateI.Principal.abstract_statement

/-- **Section 1.3** (paragraph "Relation to Mahler's method"): `f(2/3)` is transcendental, for
`f(z) = ∑_{a,b ≥ 0} z^{2^a 3^b}`.
Uses: none. -/
theorem smooth_exponent_series_transcendental :
    Summable (fun ab : ℕ × ℕ => (2 / 3 : ℂ) ^ (2 ^ ab.1 * 3 ^ ab.2)) ∧
      Transcendental ℚ (∑' ab : ℕ × ℕ, (2 / 3 : ℂ) ^ (2 ^ ab.1 * 3 ^ ab.2)) :=
  CandidateI.Principal.introduction_value

/-- **Section 1, "Functional rank"**: for every finite list in `𝓕`, without further hypotheses, the
transcendence degree of `K(z)(f_1, …, f_t)` over `K(z)` is the rank of the list. The `f_i` are given
by their equations, as in `rank_preservation`.
Uses: none.
Difference: classes are taken in `K[[z]]` modulo rational functions, and not in `K((z))/K(z)`. The rank is the same: `class_rank_eq_laurent`. -/
theorem functional_rank_eq_class_rank {I : Type} [Fintype I]
    (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i) :
    R1.functionalDegree f =
      (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) :=
  CandidateI.Principal.functional_rank S hS f R P hP hf hR equation

end Opening

/-! ## Theorem A -/

/-- **Theorem A** (Rank preservation at algebraic points; label `toc:rank`).
`P_i((V_p)_{p ∈ S_i}) f_i = R_i` with `f_i ∈ 𝓕`, `S = S_1 ∪ ⋯ ∪ S_t`. The space in (1) is
`L(P_1) + ⋯ + L(P_t) ⊂ ℚ^S`. The two equalities of the first part and the ideal are the last three
clauses; the first clause says that `y_i = f_i(α)`. In the second part nothing is assumed about `β`
in the complex embedding.
Uses: input (a) and input (b). Case (1) needs neither, case (2) needs (a) and case (3) needs (b): see `rank_preservation_case_one`,
`rank_preservation_case_two` and `rank_preservation_case_three`.
Difference: classes are taken in `K[[z]]` modulo rational functions, not in `K((z))/K(z)`. The rank is the same: `class_rank_eq_laurent`.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(β)`. -/
theorem rank_preservation [ExternalInput.Evertse] [ExternalInput.Logarithms] {I : Type} [Fintype I]
    (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i) :
    -- first part: the given complex embedding
    (∀ α : K, α ≠ 0 → ‖embed α‖ < 1 →
      -- (1) two exponent directions
      (Module.finrank ℚ ↥(⨆ i, CandidateI.Width.diffSpan
          (widen (Finset.subset_biUnion_of_mem S (Finset.mem_univ i)) (P i))) ≤ 2 ∨
      -- (2) Pisot-Salem condition
        (∃ e : ℕ, 1 ≤ e ∧ IsIntegral ℤ ((embed α)⁻¹ ^ e) ∧
          ∀ z : ℂ, IsConjRoot ℚ ((embed α)⁻¹ ^ e) z →
            z ≠ (embed α)⁻¹ ^ e → z ≠ conj ((embed α)⁻¹ ^ e) → ‖z‖ ≤ 1) ∨
      -- (3) polynomial right-hand sides
        (∀ i, ∃ Q : Polynomial K, R i = Q)) →
      ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (f i) (y i)) ∧
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = R1.functionalDegree f ∧
        R1.functionalDegree f =
          (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) ∧
        RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
          Ideal.span {Q | ∃ (c : I → K) (k : K),
            RegularValue (∑ i, c i • f i) α k ∧ Q = (∑ i, C (c i) * X i) - C k}) ∧
    -- second part: every nonzero point and every contracting place, under (1) or (3)
    ((Module.finrank ℚ ↥(⨆ i, CandidateI.Width.diffSpan
          (widen (Finset.subset_biUnion_of_mem S (Finset.mem_univ i)) (P i))) ≤ 2 ∨
        (∀ i, ∃ Q : Polynomial K, R i = Q)) →
      ∀ β : K, β ≠ 0 → ∀ (E : Type) [Field E] [NumberField E] (v : Place E)
        (φ : K →+* evaluationField v), ‖φ β‖ < 1 →
      let _ := φ.toAlgebra
      ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ β) (f i) (y i)) ∧
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = R1.functionalDegree f ∧
        R1.functionalDegree f =
          (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) ∧
        RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
          Ideal.span {Q | ∃ (c : I → K) (k : K),
            RegularValue (∑ i, c i • f i) β k ∧ Q = (∑ i, C (c i) * X i) - C k}) :=
  CandidateI.Principal.theorem_A S hS f R P hP hf hR equation

/-- **Theorem A (1)** (Rank preservation at algebraic points; label `toc:rank`): the exponent differences of all the operators together span
at most two dimensions. The conclusion holds at every contracting place of every nonzero algebraic point. The given complex embedding, for
`0 < |α| < 1`, is the case `β = α`, `φ = embed`.
Uses: none.
Difference: classes are taken in `K[[z]]` modulo rational functions, not in `K((z))/K(z)`. The rank is the same: `class_rank_eq_laurent`.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(β)`. -/
theorem rank_preservation_case_one {I : Type} [Fintype I] (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i)
    (two_directions : Module.finrank ℚ ↥(⨆ i, CandidateI.Width.diffSpan
      (widen (Finset.subset_biUnion_of_mem S (Finset.mem_univ i)) (P i))) ≤ 2)
    (β : K) (nz : β ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ β‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ β) (f i) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = R1.functionalDegree f ∧
      R1.functionalDegree f =
        (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span {Q | ∃ (c : I → K) (k : K),
          RegularValue (∑ i, c i • f i) β k ∧ Q = (∑ i, C (c i) * X i) - C k} :=
  CandidateI.Direct.theorem_A_1 S hS f R P hP hf hR equation two_directions β nz E v φ lt

/-- **Theorem A (2)** (Rank preservation at algebraic points; label `toc:rank`): the condition (PS) at `α`, in the given complex embedding.
Uses: input (a).
Difference: classes are taken in `K[[z]]` modulo rational functions, not in `K((z))/K(z)`. The rank is the same: `class_rank_eq_laurent`. -/
theorem rank_preservation_case_two [ExternalInput.Evertse] {I : Type} [Fintype I] (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) (e : ℕ) (he : 1 ≤ e) (integral : IsIntegral ℤ ((embed α)⁻¹ ^ e))
    (conjugates : ∀ z : ℂ, IsConjRoot ℚ ((embed α)⁻¹ ^ e) z →
      z ≠ (embed α)⁻¹ ^ e → z ≠ conj ((embed α)⁻¹ ^ e) → ‖z‖ ≤ 1) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (f i) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = R1.functionalDegree f ∧
      R1.functionalDegree f =
        (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
        Ideal.span {Q | ∃ (c : I → K) (k : K),
          RegularValue (∑ i, c i • f i) α k ∧ Q = (∑ i, C (c i) * X i) - C k} :=
  CandidateI.Direct.theorem_A_2 S hS f R P hP hf hR equation α nz lt e he integral conjugates

/-- **Theorem A (3)** (Rank preservation at algebraic points; label `toc:rank`): polynomial right-hand sides. The conclusion holds at every
contracting place of every nonzero algebraic point. The given complex embedding is the case `β = α`, `φ = embed`.
Uses: input (b).
Difference: classes are taken in `K[[z]]` modulo rational functions, not in `K((z))/K(z)`. The rank is the same: `class_rank_eq_laurent`.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(β)`. -/
theorem rank_preservation_case_three [ExternalInput.Logarithms] {I : Type} [Fintype I] (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (R : I → Polynomial K)
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i)
    (β : K) (nz : β ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ β‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ β) (f i) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = R1.functionalDegree f ∧
      R1.functionalDegree f =
        (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span {Q | ∃ (c : I → K) (k : K),
          RegularValue (∑ i, c i • f i) β k ∧ Q = (∑ i, C (c i) * X i) - C k} :=
  CandidateI.Direct.theorem_A_3 S hS f P hP hf R equation β nz E v φ lt

/-! ## Theorem B and Corollaries 1.1, 1.2 and 1.3 -/

section Valuations
variable {S : Alphabet} {I : Type} [Fintype I]

/-- **Theorem B** (Rank for valuation weights; label `valrank`). The weight `a_i` has modulus
`M i`, exponent modulus `b i` and polynomials of degree at most `D i`. The clause on
`R1.functionalDegree` is the sentence after the theorem: the middle term may be taken over `K(z)`.
Uses: none. -/
theorem valuation_weights_rank_and_ideal (hS : PrimeSet S) (M b D : I → ℕ) (a : ∀ i, I6B.Weight S (M i) (b i) (D i))
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let f : I → Series := fun i => PowerSeries.mk (a i).seq
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (f i) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = I6B.complexDegree f ∧
      I6B.complexDegree f = (Module.finrank K
        (Submodule.span K (Set.range fun i => I6B.periods.mkQ (a i).seq)) : Cardinal) ∧
      -- the middle term over K(z)
      R1.functionalDegree f = I6B.complexDegree f ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
        Ideal.span {P | ∃ (c : I → K) (k : K), I6B.Periodic (fun n => ∑ i, c i * (a i).seq n) ∧
          HasSum (fun n => embed (∑ i, c i * (a i).seq n) * embed α ^ n) (embed k) ∧
          P = (∑ i, C (c i) * X i) - C k} :=
  CandidateI.Principal.theorem_B hS M b D a α nz lt

/-- **Corollary 1.1** (Weighted valuations; label `valuation`), the formula. The sum of `u i` is
`Φ_{P_i}(α)`.
Uses: none. -/
theorem valuation_polynomials_rank (hS : PrimeSet S) (P : I → MvPolynomial S K)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let u : I → ℕ → ℂ := fun i n => if n = 0 then 0 else
      embed (eval (fun p : S => (n.factorization p : K)) (P i)) * embed α ^ n
    (∀ i, Summable (u i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun i => ∑' n, u i n)) =
        ((Module.finrank K (Submodule.span K (insert 1 (Set.range P))) - 1 : ℕ) : Cardinal) :=
  CandidateI.Principal.corollary_1_1 hS P α nz lt

/-- **Corollary 1.1** (Weighted valuations; label `valuation`), last sentence, in the form stated
after the corollary: all nonconstant monomials `∏ x_p^{e_p}` in all primes, together.
Uses: none. -/
theorem valuation_monomials_algebraicIndependent (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let u : {e : ℕ →₀ ℕ // e ≠ 0 ∧ ∀ p ∈ e.support, p.Prime} → ℕ → ℂ := fun e n =>
      if n = 0 then 0 else embed (e.val.prod fun p k => (n.factorization p : K) ^ k) * embed α ^ n
    (∀ e, Summable (u e)) ∧ AlgebraicIndependent K fun e => ∑' n, u e n :=
  CandidateI.Principal.corollary_1_1_monomials α nz lt

/-- **Corollary 1.2** (Lambert sums with restricted prime factors; label `smoothlambert`). The sum
of `u S` is `T_S(α)`; `Nat.factoredNumbers S` is `M_S`.
Uses: none. -/
theorem smooth_lambert_sums_algebraicIndependent (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let u : {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, p.Prime} → ℕ → ℂ := fun S d =>
      if d ∈ Nat.factoredNumbers S.val then embed α ^ d / (1 - embed α ^ d) else 0
    (∀ S, Summable (u S)) ∧ AlgebraicIndependent K fun S => ∑' d, u S d :=
  CandidateI.Principal.corollary_1_2 α nz lt

/-- **Corollary 1.2** (label `smoothlambert`), last sentence: `α = 1/2`.
Uses: none. -/
theorem smooth_lambert_sums_one_half :
    let u : {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, p.Prime} → ℕ → ℝ := fun S d =>
      if d ∈ Nat.factoredNumbers S.val then 1 / ((2 : ℝ) ^ d - 1) else 0
    (∀ S, Summable (u S)) ∧ AlgebraicIndependent K fun S => ((∑' d, u S d : ℝ) : ℂ) :=
  CandidateI.Principal.corollary_1_2_half

end Valuations

/-- **Corollary 1.3** (Infinite prime sets; label `infiniteprimes`). `Large P`: `P` is a set of primes, its upper density relative to the primes is one and `∑_{p ∈ P} 1/p = ∞`.
The families are indexed by `Index P`, the nonempty sets `S` of primes with `S \ P` finite. `Separate P φ (φ α) b` says that the values `G_S(α)` (`b = false`), or `T_S(α)`
(`b = true`), are algebraically independent over `K`, where `K` is embedded by `φ`; `Joint P φ (φ α)` says it of the two families together.
The clauses, for one `P` and every nonzero algebraic `α`:
(1) each family, at every place of `ℚ(α)` and for every embedding `φ` of `K` in the field of that place with `|φ(α)| < 1`;
(2) both together at one contracting place, if there is one, for embeddings `σ v` fixed in advance that extend the one of `ℚ(α)`;
(3) the same when only the existence of a contracting place is given: the embedding is part of the conclusion;
(4) both together in the given complex embedding, under the condition of Theorem A (2);
(5) the family `T_S` in the given complex embedding, if `|α| < 1`. It is a case of (1);
(6) both together at `α = 1/b`, `b ≥ 2` an integer.
Uses: input (a) for the joint statements (2), (3), (4), (6), and input (b) for the family `G_S` in (1). The choice of `P` uses neither (`InfinitePrimes.exists_selected`), and
neither does the family `T_S` in (1) and (5) (`InfinitePrimes.finite_T_place`, `InfinitePrimes.separate_complex_T`).
Difference: in (1) the embedding is arbitrary; the article fixes one. -/
theorem infinite_prime_sets [ExternalInput.Evertse] [ExternalInput.Logarithms] :
    ∃ P : Set ℕ, Large P ∧
      (∀ α : K, α ≠ 0 →
        (∀ (v : Place ℚ⟮α⟯) (φ : K →+* evaluationField v), ‖φ α‖ < 1 →
          ∀ b : Bool, Separate P φ (φ α) b) ∧
        (∀ (r : PlaceRealization ℚ⟮α⟯)
          (σ : (v : Place ℚ⟮α⟯) → K →+* evaluationField v),
          (∀ v (x : ℚ⟮α⟯), σ v (x : K) = r.inclusion v (completionEmbedding v x)) →
          (∃ v, ‖σ v α‖ < 1) → ∃ v, ‖σ v α‖ < 1 ∧ Joint P (σ v) (σ v α)) ∧
        ((∃ v : Place ℚ⟮α⟯, mag v (pointGenerator α) < 1) →
          ∃ (v : Place ℚ⟮α⟯) (φ : K →+* evaluationField v),
            (∀ x : ℚ⟮α⟯, φ (x : K) = evaluationInclusion v (completionEmbedding v x)) ∧
            mag v (pointGenerator α) < 1 ∧ ‖φ α‖ < 1 ∧ Joint P φ (φ α)) ∧
        (‖embed α‖ < 1 → (∃ e : ℕ, 1 ≤ e ∧ PisotSalem α e) → Joint P embed (embed α)) ∧
        (‖embed α‖ < 1 → Separate P embed (embed α) true)) ∧
      (∀ b : ℤ, 2 ≤ b → Joint P embed (1 / (b : ℂ))) :=
  CandidateI.Direct.corollary_1_3

/-- **Abstract**, fourth paragraph, last two sentences. There is a set `P` of primes of upper relative density one such that, for every algebraic `α` with `0 < |α| < 1`, the sums
of `α^d / (1 - α^d)` over the integers `d` all of whose prime factors lie in `S` (`Smooth S d`) are algebraically independent over `K` as `S` ranges over all nonempty subsets of `P`.
There are `2^ℵ₀` of these sets (`Cardinal.continuum`). The last clause is the case `α = 1/2`: the sums of `1/(2^d - 1)` over the same `d`, subsums of the Erdős–Borwein series.
Uses: none. -/
theorem infinite_lambert_subsums :
    ∃ P : Set ℕ, Large P ∧ Cardinal.mk {S : Set ℕ // S.Nonempty ∧ S ⊆ P} = Cardinal.continuum ∧
      (∀ α : K, α ≠ 0 → ‖embed α‖ < 1 →
        let u : {S : Set ℕ // S.Nonempty ∧ S ⊆ P} → ℕ → ℂ := fun S d =>
          if Smooth S.val d then embed α ^ d / (1 - embed α ^ d) else 0
        (∀ S, Summable (u S)) ∧ AlgebraicIndependent K fun S => ∑' d, u S d) ∧
      let w : {S : Set ℕ // S.Nonempty ∧ S ⊆ P} → ℕ → ℝ := fun S d =>
        if Smooth S.val d then 1 / ((2 : ℝ) ^ d - 1) else 0
      (∀ S, Summable (w S)) ∧ AlgebraicIndependent K fun S => ((∑' d, w S d : ℝ) : ℂ) :=
  CandidateI.Direct.abstract_infinite_subsums

/-! ## Theorem 2.1 -/

section Operators
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Lemma 3.1, existence** (Uniqueness of the seed expansion; label `seed`), for a list and over a
common alphabet: every finite list in `𝓕`, given by equations as in `rank_preservation`, is a list `F_{B_i}` with
regular symbols over one finite set of primes `T`, which contains the primes of all the conductors. The rank of the
list is the rank of the classes of the symbols. So the theorems below on `F_{B_i}` apply to every
list in `𝓕`.
Uses: none. -/
theorem exists_symbols
    (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i) :
    ∃ (T : Alphabet) (hT : PrimeSet T) (L : Labels) (B : I → L → RowRing T),
      (∀ i, S i ⊆ T) ∧ (∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ T) ∧
      (∀ i j, RegularOperator T (B i j)) ∧ (∀ i, f i = action hT (B i)) ∧
      Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) = Operators.classRank B :=
  CandidateI.Principal.symbols_of_list S hS f R P hP hf hR equation

/-- **Theorem 2.1 (a)** (Rank of a list of rational operators; label `main`). Functions, with
the ideal of relations. The base field is `E(z)` for any field `E ⊇ K`: `E = K` and `E = ℂ` are the two
cases of the paper. `F i` is `F_{B_i}` in `E((z))`, `A` is the polynomial vector `C` of the paper,
and `r` is the rational function `F_C`.
Uses: none. -/
theorem symbols_functional_rank (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) (E : Type) [Field E] [Algebra K E] :
    letI : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
      CoeffExtension.rationalLaurent.toAlgebra
    let F : I → LaurentSeries E := fun i => Functional.formalMap (action hS (B i))
    Algebra.trdeg (FractionRing (Polynomial E))
        (IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range F)) =
      (Operators.classRank B : Cardinal) ∧
    RingHom.ker (aeval F : MvPolynomial I (FractionRing (Polynomial E)) →ₐ[_] _).toRingHom =
      Ideal.span {P | ∃ (c : I → K) (A : L → MvPolynomial S K) (r : FractionRing (Polynomial E)),
        (∀ j, (A j : RowRing S) = ∑ i, c i • B i j) ∧
        CoeffExtension.rationalLaurent r = Functional.formalMap (expression S L A) ∧
        P = (∑ i, C (Functional.constMap (c i)) * X i) - C r} :=
  CandidateI.Principal.theorem_2_1_a hS B reg E

/-- **Theorem 2.1 (b)** (Rank of a list of rational operators; label `main`). Pisot-Salem
condition (PS), with the ideal of relations. `(embed α)⁻¹ ^ e` is `β_e`.
Uses: input (a). -/
theorem symbols_values_of_pisot_salem [ExternalInput.Evertse] (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) (e : ℕ) (he : 1 ≤ e)
    (integral : IsIntegral ℤ ((embed α)⁻¹ ^ e))
    (conjugates : ∀ σ : ℚ⟮(embed α)⁻¹ ^ e⟯ →ₐ[ℚ] ℂ,
      let b := σ (IntermediateField.AdjoinSimple.gen ℚ ((embed α)⁻¹ ^ e))
      b ≠ (embed α)⁻¹ ^ e → b ≠ conj ((embed α)⁻¹ ^ e) → ‖b‖ ≤ 1) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom = Ideal.span (idealForms B α) :=
  CandidateI.Principal.theorem_2_1_b hS B reg α nz lt e he integral conjugates

/-- **Theorem 2.1 (c)** (Rank of a list of rational operators; label `main`). One place for
all lists, with the ideal of relations. `r` is the realization of `ℚ(α)` at every place, and `σ v` is
the embedding of `K` at `v` that extends it. The place `v` is chosen before `S` and the list.
Uses: input (a).
Difference: `r` and `σ` are arbitrary at every place. The paper takes the given complex embedding at the initial place, which is one
of these choices: `exists_realization_of_embed`. -/
theorem symbols_values_at_common_place [ExternalInput.Evertse] (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1)
    (r : PlaceRealization ℚ⟮α⟯) (σ : (v : Place ℚ⟮α⟯) → K →+* evaluationField v)
    (extends_r : ∀ v (x : ℚ⟮α⟯), σ v (x : K) = r.inclusion v (completionEmbedding v x)) :
    ∃ v : Place ℚ⟮α⟯, ‖σ v α‖ < 1 ∧
      ∀ (S : Alphabet) (hS : PrimeSet S) (L : Labels) (I : Type) [Fintype I]
        (B : I → L → RowRing S), (∀ i j, RegularOperator S (B i j)) →
        let _ := (σ v).toAlgebra
        ∃ y : I → evaluationField v, (∀ i, Absolute (σ v) (σ v α) (action hS (B i)) (y i)) ∧
          Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
            (Operators.classRank B : Cardinal) ∧
          RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
            Ideal.span (idealForms B α) :=
  CandidateI.Principal.theorem_2_1_c α nz lt r σ extends_r

end Operators

/-! ## Theorem 2.8 -/

section Face
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Theorem 2.8** (Two-prime face criterion; label `face`). `Γ` is the constant `C` of the paper.
Uses: none.
Difference: nothing is assumed about the conductors of the seeds, which Section 2 of the paper
takes supported on `S`. -/
theorem symbols_values_of_two_prime_faces (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) (c Γ : ℝ) (hc : 0 < c) (hΓ : 1 ≤ Γ)
    {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ i, 1 < b i)
    (support : ∀ s ∈ listSupport B,
      -- (i)
      (s : ℝ) / ((p : ℝ) ^ s.factorization p * (q : ℝ) ^ s.factorization q) ≤ Γ ∨
      -- (ii)
      c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p ∨
      -- (iii)
      ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom = Ideal.span (idealForms B α) :=
  CandidateI.Principal.theorem_2_8 hS B reg p q hp hq ne c Γ hc hΓ b hb support α nz lt

end Face

/-! ## Theorem 5.1 -/

/-- **Theorem 5.1** (Order of contact; label `fixedorder`). The variable `none` is `z`, and
`some i` is `U_i`. The bound on the order contains `P(z, f(z)) ≠ 0`. The constant `C_d` is chosen
before `H` and `P`.
Uses: none. -/
theorem zero_estimate_of_fixed_list {S : Alphabet} (hS : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (independent : LinearIndependent K fun i => Operators.symbolClass (B i)) (d : ℕ) :
    ∃ C_d : ℕ, ∀ (H : ℕ) (P : MvPolynomial (Option I) K), P ≠ 0 →
      (∀ m ∈ P.support, m none ≤ H ∧ ∑ i, m (some i) ≤ d) →
      (aeval (fun o : Option I => o.elim PowerSeries.X fun i => action hS (B i)) P : Series).order
        ≤ (C_d * (H + 1) : ℕ) :=
  CandidateI.Principal.theorem_5_1 hS B reg independent d

/-! ## Theorems 6.3 and 8.1, and the bound with one common prime -/

section Supports
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Theorem 6.3** (Strict cover criterion; label `paircones`). The first part is the display
(shifts) of Section 6 with `H = exp M`, `G = M²`; `N` is the set `𝓝`, and `sumsAtMost N d` is
`𝓣_d`. The constant `c₀` does not depend on `d` or `J`. `∑ p, b i p` is `‖b_i‖₁`.
Uses: input (a).
Difference: `conductors` states as a hypothesis the convention of Section 2 of the paper, which
enlarges `S` to contain the primes dividing every conductor used. By `exists_symbols` every list in
`𝓕` has symbols that satisfy it. -/
theorem symbols_values_of_strict_cover [ExternalInput.Evertse] (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (conductors : ∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] (b : ι → S → ℝ) (hb : ∀ i p, 0 ≤ b i p) (hb₁ : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cover : ∀ x ∈ limitingSupport B, ∃ i, ∀ p, b i p ≤ x p) :
    -- the assertion (shifts) with H = exp M and G = M²
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (d : ℕ) (J : ℝ), ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      let H := Real.exp M
      let N : Set ℕ := {n | 0 < n ∧ (n : ℝ) ≤ J * H ∧
        ∃ s : ℕ, s ∈ listSupport B ∧ H / (M : ℝ) ^ (Fintype.card S + 2) ≤ s ∧ s ∣ n}
      ∃ 𝓔 : Finset ℤ, (∀ j ∈ 𝓔, 0 ≤ j ∧ (j : ℝ) ≤ H) ∧ c₀ * H / (M ^ 2 : ℕ) ≤ 𝓔.card ∧
        ∀ x y : ℤ, (∃ j ∈ 𝓔, ∃ t ∈ sumsAtMost N d, x = j + t) →
          (∃ j ∈ 𝓔, ∃ t ∈ sumsAtMost N d, y = j + t) → x < y → x + (M ^ 2 : ℕ) < y) ∧
    -- values and ideal
    ∀ α : K, α ≠ 0 → ‖embed α‖ < 1 →
      ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (action hS (B i)) (y i)) ∧
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
          (Operators.classRank B : Cardinal) ∧
        RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
          Ideal.span (idealForms B α) :=
  CandidateI.Principal.theorem_6_3 hS B reg conductors b hb hb₁ strict cover

/-- **Theorem 8.1, under the support condition of Theorem 6.3** (Lower bounds at a prescribed place;
label `localbound`).
Uses: input (a).
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: `conductors` is a hypothesis, as in `symbols_values_of_strict_cover`. -/
theorem lower_bound_of_strict_cover [ExternalInput.Evertse] (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (conductors : ∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] (b : ι → S → ℝ) (hb : ∀ i p, 0 ≤ b i p) (hb₁ : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cover : ∀ x ∈ limitingSupport B, ∃ i, ∀ p, b i p ≤ x p)
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span (idealForms B α) ∧
      ∀ u : ℕ, ∃ C₁ h₀ : ℝ, 0 < C₁ ∧ ∀ R : MvPolynomial I ℤ,
        MvPolynomial.map (Int.castRingHom K) R ∉ Ideal.span (idealForms B α) →
        R.totalDegree ≤ u →
        let h := Real.log (2 + ((R.support.sup fun m => (R.coeff m).natAbs : ℕ) : ℝ))
        h₀ ≤ h → Real.exp (-(C₁ * h)) ≤ ‖eval₂Hom (Int.castRingHom _) y R‖ :=
  CandidateI.Principal.theorem_8_1_cover hS B reg conductors b hb hb₁ strict cover α nz E v φ lt

/-- **Theorem 8.1, under the support condition of Theorem 2.8** (Lower bounds at a prescribed place;
label `localbound`). `Real.log 3 / Real.log 2` is `log₂ 3`, so the last exponent is the `a` of the
paper.
Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: nothing is assumed about the conductors of the seeds, as in `symbols_values_of_two_prime_faces`. -/
theorem lower_bound_of_two_prime_faces (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) (c Γ : ℝ) (hc : 0 < c) (hΓ : 1 ≤ Γ)
    {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ i, 1 < b i)
    (support : ∀ s ∈ listSupport B,
      (s : ℝ) / ((p : ℝ) ^ s.factorization p * (q : ℝ) ^ s.factorization q) ≤ Γ ∨
      c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p ∨
      ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j)
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span (idealForms B α) ∧
      ∀ u : ℕ, ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ R : MvPolynomial I ℤ,
        MvPolynomial.map (Int.castRingHom K) R ∉ Ideal.span (idealForms B α) →
        R.totalDegree ≤ u →
        let h := Real.log (2 + ((R.support.sup fun m => (R.coeff m).natAbs : ℕ) : ℝ))
        h₀ ≤ h →
        Real.exp (-(C₁ * h * Real.exp (C₂ * Real.log (Real.log h) ^
          (1 + 1 / (Real.log 3 / Real.log 2 - 1))))) ≤ ‖eval₂Hom (Int.castRingHom _) y R‖ :=
  CandidateI.Principal.theorem_8_1_face hS B reg p q hp hq ne c Γ hc hΓ b hb support α nz E v φ lt

/-- **One common prime** (paragraph of Section 8; label `commonprime`): every supported dilation
satisfies condition (ii) of Theorem 2.8 for the same `p`. `Γ` is the constant `C` of the paper.
Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: `R(y) ≠ 0` is a separate clause, because `0⁻¹ = 0` in Lean. -/
theorem lower_bound_of_common_prime (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (p : ℕ) (hp : p ∈ S) (c Γ : ℝ) (hc : 0 < c)
    (support : ∀ s ∈ listSupport B, c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p)
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span (idealForms B α) ∧
      -- integer coefficients
      (∀ u : ℕ, ∃ C₁ h₀ : ℝ, 0 < C₁ ∧ ∀ R : MvPolynomial I ℤ,
        MvPolynomial.map (Int.castRingHom K) R ∉ Ideal.span (idealForms B α) →
        R.totalDegree ≤ u →
        let h := Real.log (2 + ((R.support.sup fun m => (R.coeff m).natAbs : ℕ) : ℝ))
        h₀ ≤ h → Real.exp (-(C₁ * h)) ≤ ‖eval₂Hom (Int.castRingHom _) y R‖) ∧
      -- coefficients in a fixed number field
      ∀ u : ℕ, 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
        ∃ C : ℝ, ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
          MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (idealForms B α) →
          eval₂Hom (φ.comp (algebraMap E₀ K)) y R ≠ 0 ∧
          Real.posLog ‖eval₂Hom (φ.comp (algebraMap E₀ K)) y R‖⁻¹ ≤ C * (1 + haff R) :=
  CandidateI.Principal.common_prime hS B reg p hp c Γ hc support α nz E v φ lt

end Supports

/-! ## Theorem 9.2 -/

section FiniteTrace
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Theorem 9.2 as stated in the introduction** (Finite trace of the limiting support): the
conclusions of Theorem A for `f_i ∈ 𝓕`, given by equations as in `rank_preservation`. The limiting support of the list is defined by
symbols `B_i` with `f_i = F_{B_i}`. The first clause says that such symbols exist. The second holds
for any choice of them, so it does not need Lemma 9.1, by which the trace does not depend on the
choice.
Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: classes are taken in `K[[z]]` modulo rational functions, as in `rank_preservation`. -/
theorem rank_preservation_of_finite_trace
    (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i) :
    (∃ (T : Alphabet) (hT : PrimeSet T) (L : Labels) (B : I → L → RowRing T),
      (∀ i j, RegularOperator T (B i j)) ∧ ∀ i, f i = action hT (B i)) ∧
    ∀ (T : Alphabet) (hT : PrimeSet T) (L : Labels) (B : I → L → RowRing T),
      (∀ i j, RegularOperator T (B i j)) → (∀ i, f i = action hT (B i)) →
      ∀ p : ℕ, p.Prime → (trace B p).Finite →
      ∀ α : K, α ≠ 0 → ∀ (E : Type) [Field E] [NumberField E] (v : Place E)
        (φ : K →+* evaluationField v), ‖φ α‖ < 1 →
      let _ := φ.toAlgebra
      ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ α) (f i) (y i)) ∧
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = R1.functionalDegree f ∧
        R1.functionalDegree f =
          (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) ∧
        RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
          Ideal.span {Q | ∃ (c : I → K) (k : K),
            RegularValue (∑ i, c i • f i) α k ∧ Q = (∑ i, C (c i) * X i) - C k} :=
  CandidateI.Principal.theorem_9_2_introduction S hS f R P hP hf hR equation

/-- **Theorem 9.2 (a), (c)** (Finite trace of the limiting support; label `thin`), for a list of symbols.
Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: `R(y) ≠ 0` is a separate clause, because `0⁻¹ = 0` in Lean. -/
theorem finite_trace_values_and_bound (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (p : ℕ) (hp : p.Prime) (finite_trace : (trace B p).Finite)
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ α) (action hS (B i)) (y i)) ∧
      -- (a)
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
          (Operators.classRank B : Cardinal) ∧
        RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
          Ideal.span (idealForms B α)) ∧
      -- (c)
      (∀ u : ℕ, 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
          MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (idealForms B α) →
          eval₂Hom (φ.comp (algebraMap E₀ K)) y R ≠ 0 ∧
          Real.posLog ‖eval₂Hom (φ.comp (algebraMap E₀ K)) y R‖⁻¹ ≤ C * (1 + haff R) ^ (1 + ε)) :=
  CandidateI.Principal.theorem_9_2_ac hS B reg p hp finite_trace α nz E v φ lt

/-- **Theorem 9.2 (b)** (Finite trace of the limiting support; label `thin`), from Lemma 3.3
(Minimal sums; label `ev`).
Uses: input (a), only through the hypothesis `lemma_ev`.
Difference: Lemma 3.3 is a hypothesis of this theorem; the paper proves it from input (a). The theorem
without this hypothesis is `finite_trace_linear_bound_of_evertse`, in `PublishedInputs.lean`.
Difference: the place and the clause `R(y) ≠ 0` are as in `finite_trace_values_and_bound`. -/
theorem finite_trace_linear_bound
    -- Lemma 3.3 (Minimal sums), as printed, for every finite set of primes
    (lemma_ev : ∀ T : Alphabet, PrimeSet T → ∀ γ ε : ℝ, 0 < γ → 0 < ε → ∀ len : ℕ,
      ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
        ∀ (J : Type) [DecidableEq J] (t : Finset J) (y : J → ℤ), t.card ≤ len →
          (∀ i ∈ t, y i ≠ 0) → ∑ i ∈ t, y i = 0 →
          (∀ t' ⊆ t, t'.Nonempty → t' ≠ t → ∑ i ∈ t', y i ≠ 0) →
          ((∏ i ∈ t, (|(y i : ℚ)| * ∏ p ∈ T, padicNorm p (y i)) : ℚ) : ℝ) ≤ L ^ γ →
          ∀ i ∈ t, ∀ j ∈ t,
            ((max ((y i : ℚ) / y j).num.natAbs ((y i : ℚ) / y j).den : ℕ) : ℝ) ≤ L ^ (γ + ε))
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
  CandidateI.Principal.theorem_9_2_b lemma_ev hS B reg p hp finite_trace α nz E v φ lt

end FiniteTrace

/-- **Theorem 9.2** (Finite trace of the limiting support; label `thin`), for a list of symbols: the values exist, and (a), (b), (c) hold.
Uses: input (a), for (b) only: `finite_trace_values_and_bound` has (a) and (c) without it.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: clauses (b) and (c) say `R(y) ≠ 0` explicitly, because in Lean `0⁻¹ = 0`. -/
theorem finite_trace_three_assertions [ExternalInput.Evertse] {S : Alphabet} {L : Labels} {I : Type} [Fintype I]
    (hS : PrimeSet S) (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (p : ℕ) (hp : p.Prime) (finite_trace : (trace B p).Finite)
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v, (∀ i, Absolute φ (φ α) (I4Base.Operators.action hS (B i)) (y i)) ∧
      -- (a)
      (Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
          (Operators.classRank B : Cardinal) ∧
        RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
          Ideal.span (idealForms B α)) ∧
      -- (b)
      (∀ u : ℕ, 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
        ∃ C : ℝ, ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
          MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (idealForms B α) →
          eval₂Hom (φ.comp (algebraMap E₀ K)) y R ≠ 0 ∧
          Real.posLog ‖eval₂Hom (φ.comp (algebraMap E₀ K)) y R‖⁻¹ ≤ C * (1 + haff R)) ∧
      -- (c)
      (∀ u : ℕ, 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ R : MvPolynomial I E₀, R.totalDegree ≤ u →
          MvPolynomial.map (algebraMap E₀ K) R ∉ Ideal.span (idealForms B α) →
          eval₂Hom (φ.comp (algebraMap E₀ K)) y R ≠ 0 ∧
          Real.posLog ‖eval₂Hom (φ.comp (algebraMap E₀ K)) y R‖⁻¹ ≤ C * (1 + haff R) ^ (1 + ε)) :=
  CandidateI.Direct.theorem_9_2 hS B reg p hp finite_trace α nz E v φ lt

/-- **Theorem 10.1** (Degree descent under the band condition; label `descent`), first assertion: at some contracting place of `ℚ(α)` the
series converge absolutely and their values are algebraically independent over the field of all algebraic numbers. `α` is the point of the
article, `0 < |α| < 1` in the given complex embedding. `A` is the list of Section 10: for each `i` a type (`ι`, or a conductor, a vector of its
integral basis and an order) and rational weights `c_i(s)`, and `A.series i` is `F_i`. `growth`: for `s ≤ X` the weights and a common denominator
are at most `(X + 2)^p`. `band`: for every sufficiently large `T` and each type, the rows `(c_i(s))_i` with `T ≤ log s ≤ T^B` span the whole
space. The measure of Theorem 10.1 is `band_measure` in `Results.lean`.
Uses: input (a).
Difference: `r` and `σ`, the embeddings at the places, are arbitrary, as in `symbols_values_at_common_place`.
Difference: `bases` is any choice of integral bases for the conductors, and the list is not empty. -/
theorem band_independence_at_place [ExternalInput.Evertse] {bases : CandidateI.AnyBasis.Bases} {S : Alphabet} {I : Type} [Fintype I]
    [Nonempty I] (hS : PrimeSet S) (A : CandidateI.AnyBasis.Data bases S I) {p : ℕ} (growth : A.Bounded p)
    {B : ℝ} (hB : 1 < B) (band : ∀ᶠ T : ℝ in Filter.atTop, A.Spans T (T ^ B))
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1)
    (r : PlaceRealization ℚ⟮α⟯) (σ : (v : Place ℚ⟮α⟯) → K →+* evaluationField v)
    (extends_r : ∀ v (x : ℚ⟮α⟯), σ v (x : K) = r.inclusion v (completionEmbedding v x)) :
    ∃ v : Place ℚ⟮α⟯, ‖σ v α‖ < 1 ∧
      let _ := (σ v).toAlgebra
      ∃ y : I → evaluationField v,
        (∀ i, Absolute (σ v) (σ v α) (PowerSeries.map (algebraMap ℚ K) (A.series i)) (y i)) ∧ AlgebraicIndependent K y :=
  CandidateI.Direct.theorem_10_1 hS A growth hB band α nz lt r σ extends_r

/-! ## Theorem 14.1 and Corollary 14.4 -/

section Sparse
variable {S : Alphabet} {I : Type} [Fintype I]

/-- **Theorem 14.1** (Values for polynomial right-hand sides; label `sp:t`), rank and relations.
`ξ i = β_i + F_{B_i}(α)`, and `u i` is the series of `F_{B_i}(α)`.
Uses: input (b). -/
theorem polynomial_seed_values [ExternalInput.Logarithms] (hS : PrimeSet S) (B : I → RowRing S) (reg : ∀ i, RegularOperator S (B i))
    (β : I → K) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let u : I → (S →₀ ℕ) → ℂ := fun i a =>
      embed (MvPowerSeries.coeff a (B i)) * embed α ^ index S a
    let ξ : I → ℂ := fun i => embed (β i) + ∑' a, u i a
    (∀ i, Summable fun a => ‖u i a‖) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range ξ)) =
      (Module.finrank K (Submodule.span K
        (Set.range fun i => (Operators.polynomialRows S).mkQ (B i))) : Cardinal) ∧
    RingHom.ker (aeval ξ : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
      Ideal.span {P | ∃ (c : I → K) (k : K), (∑ i, c i • B i) ∈ Operators.polynomialRows S ∧
        embed k = ∑' a : S →₀ ℕ,
          embed (MvPowerSeries.coeff a (∑ i, c i • B i)) * embed α ^ index S a ∧
        P = (∑ i, C (c i) * (X i - C (β i))) - C k} :=
  CandidateI.Principal.theorem_14_1 hS B reg β α nz lt

/-- **Theorem 14.1** (label `sp:t`), the lower bound (label `sp:measure`). `C` and `δ` are chosen
before the degree `u`. `independent` says that the classes of the `B_i` modulo polynomials are
independent over `E`.
Uses: input (b).
Difference: `A(ξ) ≠ 0` is a separate clause, because `log 0 = 0` in Lean.
Difference: `E` is a number field with any embedding `τ` in `ℂ`, not only the given one. -/
theorem polynomial_seed_lower_bound [ExternalInput.Logarithms] (hS : PrimeSet S) (E : Type) [Field E] [NumberField E]
    (τ : E →+* ℂ) (B : I → MvPowerSeries S E)
    (reg : ∀ i, ∃ N D : MvPolynomial S E, D.coeff 0 = 1 ∧ (D : MvPowerSeries S E) * B i = N)
    (independent : ∀ (c : I → E) (Q : MvPolynomial S E), ∑ i, c i • B i = Q → ∀ i, c i = 0)
    (β : I → E) (α : E) (nz : α ≠ 0) (lt : ‖τ α‖ < 1) :
    let u : I → (S →₀ ℕ) → ℂ := fun i a => τ (MvPowerSeries.coeff a (B i)) * τ α ^ index S a
    let ξ : I → ℂ := fun i => τ (β i) + ∑' a, u i a
    (∀ i, Summable fun a => ‖u i a‖) ∧
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      (∀ A : MvPolynomial I (𝓞 E), A ≠ 0 →
        0 < ‖eval₂Hom (τ.comp (algebraMap (𝓞 E) E)) ξ A‖) ∧
      ∀ u : ℕ, ∃ h₀ : ℝ, ∀ A : MvPolynomial I (𝓞 E), A ≠ 0 → A.totalDegree ≤ u →
        let h := Real.log (max 1 (I4Dispersa.Printed.coefficientHouse A))
        h₀ ≤ h → -(C * h * Real.exp (C * Real.log h ^ (1 - δ))) ≤
          Real.log ‖eval₂Hom (τ.comp (algebraMap (𝓞 E) E)) ξ A‖ :=
  CandidateI.Principal.theorem_14_1_measure hS E τ B reg independent β α nz lt

/-- **The series displayed after Theorem 14.1** (Section 14), the value at `2/3` of the solution of
`G(z) = z + G(z²) + G(z³) + G(z⁵)`: its sum is transcendental. The quotient of factorials is an
integer. That the sum is this value is `CandidateI.PascalTriple.pascal_two_thirds_triples`.
Uses: input (b). -/
theorem three_prime_series_transcendental [ExternalInput.Logarithms] :
    Summable (fun t : ℕ × ℕ × ℕ =>
      (((t.1 + t.2.1 + t.2.2).factorial /
        (t.1.factorial * t.2.1.factorial * t.2.2.factorial) : ℕ) : ℂ) *
        (2 / 3 : ℂ) ^ (2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2)) ∧
    Transcendental K (∑' t : ℕ × ℕ × ℕ,
      (((t.1 + t.2.1 + t.2.2).factorial /
        (t.1.factorial * t.2.1.factorial * t.2.2.factorial) : ℕ) : ℂ) *
        (2 / 3 : ℂ) ^ (2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2)) :=
  CandidateI.Principal.series_after_14_1

/-- **Corollary 14.4** (Polynomial right-hand sides at contracting places; label `sp:finite`),
rank and relations.
Uses: input (b).
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`. -/
theorem polynomial_seed_values_at_place [ExternalInput.Logarithms] (hS : PrimeSet S) (B : I → RowRing S) (reg : ∀ i, RegularOperator S (B i))
    (β : I → K) (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    let u : I → (S →₀ ℕ) → evaluationField v := fun i a =>
      φ (MvPowerSeries.coeff a (B i)) * φ α ^ index S a
    let ξ : I → evaluationField v := fun i => φ (β i) + ∑' a, u i a
    (∀ i, Summable fun a => ‖u i a‖) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range ξ)) =
      (Module.finrank K (Submodule.span K
        (Set.range fun i => (Operators.polynomialRows S).mkQ (B i))) : Cardinal) ∧
    RingHom.ker (aeval ξ : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
      Ideal.span {P | ∃ (c : I → K) (k : K), (∑ i, c i • B i) ∈ Operators.polynomialRows S ∧
        φ k = ∑' a : S →₀ ℕ, φ (MvPowerSeries.coeff a (∑ i, c i • B i)) * φ α ^ index S a ∧
        P = (∑ i, C (c i) * (X i - C (β i))) - C k} :=
  CandidateI.Principal.corollary_14_4 hS B reg β α nz E v φ lt

/-- **Corollary 14.4** (label `sp:finite`), the lower bound of Theorem 14.1 at a contracting place.
The data lie in the number field `E ⊂ K`.
Uses: input (b).
Difference: `A(ξ) ≠ 0` is a separate clause, because `log 0 = 0` in Lean.
Difference: the contracting place may belong to any number field `E₁`; the paper has `ℚ(α)`. -/
theorem polynomial_seed_lower_bound_at_place [ExternalInput.Logarithms] (hS : PrimeSet S) (E : IntermediateField ℚ K) [NumberField E]
    (B : I → MvPowerSeries S E)
    (reg : ∀ i, ∃ N D : MvPolynomial S E, D.coeff 0 = 1 ∧ (D : MvPowerSeries S E) * B i = N)
    (independent : ∀ (c : I → E) (Q : MvPolynomial S E), ∑ i, c i • B i = Q → ∀ i, c i = 0)
    (β : I → E) (α : E) (nz : α ≠ 0) (E₁ : Type) [Field E₁] [NumberField E₁] (v : Place E₁)
    (φ : K →+* evaluationField v) (lt : ‖φ (α : K)‖ < 1) :
    let τ : E →+* evaluationField v := φ.comp (algebraMap E K)
    let u : I → (S →₀ ℕ) → evaluationField v := fun i a =>
      τ (MvPowerSeries.coeff a (B i)) * τ α ^ index S a
    let ξ : I → evaluationField v := fun i => τ (β i) + ∑' a, u i a
    (∀ i, Summable fun a => ‖u i a‖) ∧
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      (∀ A : MvPolynomial I (𝓞 E), A ≠ 0 →
        0 < ‖eval₂Hom (τ.comp (algebraMap (𝓞 E) E)) ξ A‖) ∧
      ∀ u : ℕ, ∃ h₀ : ℝ, ∀ A : MvPolynomial I (𝓞 E), A ≠ 0 → A.totalDegree ≤ u →
        let h := Real.log (max 1 (I4Dispersa.Printed.coefficientHouse A))
        h₀ ≤ h → -(C * h * Real.exp (C * Real.log h ^ (1 - δ))) ≤
          Real.log ‖eval₂Hom (τ.comp (algebraMap (𝓞 E) E)) ξ A‖ :=
  CandidateI.Principal.corollary_14_4_measure hS E B reg independent β α nz E₁ v φ lt

end Sparse

/-! ## Corollaries 15.4 and 17.3 -/

/-- **Corollary 15.4** (Valuation weights at a finite place; label `valfinite`): the rank and the
ideal of Theorem B at a contracting place. The weights are as in `valuation_weights_rank_and_ideal`. The set `S` consists
of pairwise coprime integers `≥ 2`, as in Corollary 15.1 (`coprimebases`); a finite set of primes is
a case (`I6B.prime_bases`).
Uses: none.
Difference: the place may belong to any number field `E`; the paper has `E = ℚ(α)`. It may also be
infinite, which gives the rank and ideal of Theorem B for pairwise coprime bases. -/
theorem valuation_weights_at_place {S : Alphabet} {I : Type} [Fintype I] (hS : I6B.Bases S) (M b D : I → ℕ)
    (a : ∀ i, I6B.Weight S (M i) (b i) (D i))
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    ∃ y : I → evaluationField v,
      (∀ i, Absolute φ (φ α) (PowerSeries.mk (a i).seq) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (Module.finrank K
        (Submodule.span K (Set.range fun i => I6B.periods.mkQ (a i).seq)) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span {P | ∃ (c : I → K) (k : K), I6B.Periodic (fun n => ∑ i, c i * (a i).seq n) ∧
          HasSum (fun n => φ (∑ i, c i * (a i).seq n) * φ α ^ n) (φ k) ∧
          P = (∑ i, C (c i) * X i) - C k} :=
  CandidateI.Principal.corollary_15_4 hS M b D a α nz E v φ lt

/-- **Corollary 17.3** (A single orbit; label `singleorbit`), first assertion: the conclusion of
Theorem 2.1 (c) for every nonzero `α` with a contracting place `v₀`, finite or infinite. Nothing is
assumed about the complex conjugates of `α`. The other data are as in `symbols_values_at_common_place`; the place `v`
is chosen before `S` and the list. With the rank in `functional_rank_eq_class_rank` and `exists_symbols`, this is
the sentence of the abstract on one place for all lists.
Uses: input (a).
Difference: `r` and `σ` are arbitrary at every place, as in `symbols_values_at_common_place`. -/
theorem common_place_of_contracting_place [ExternalInput.Evertse] (α : K) (nz : α ≠ 0)
    (r : PlaceRealization ℚ⟮α⟯) (σ : (v : Place ℚ⟮α⟯) → K →+* evaluationField v)
    (extends_r : ∀ v (x : ℚ⟮α⟯), σ v (x : K) = r.inclusion v (completionEmbedding v x))
    (v₀ : Place ℚ⟮α⟯) (lt : ‖σ v₀ α‖ < 1) :
    ∃ v : Place ℚ⟮α⟯, ‖σ v α‖ < 1 ∧
      ∀ (S : Alphabet) (hS : PrimeSet S) (L : Labels) (I : Type) [Fintype I]
        (B : I → L → RowRing S), (∀ i j, RegularOperator S (B i j)) →
        let _ := (σ v).toAlgebra
        ∃ y : I → evaluationField v, (∀ i, Absolute (σ v) (σ v α) (action hS (B i)) (y i)) ∧
          Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
            (Operators.classRank B : Cardinal) ∧
          RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
            Ideal.span (idealForms B α) :=
  CandidateI.Principal.corollary_17_3 α nz r σ extends_r v₀ lt

end
end MahlerEquations.ArticleI

/-! ## The same theorems under the numbers of the article

If a number has several names here, each has one part of the statement: `corollary_1_1`, `corollary_1_2`, `theorem_14_1` and `corollary_14_4` are the
first part. `corollary_17_3` is the first assertion; the second is `transfer_along_orbit` in `Results.lean`. `theorem_9_2_b` has Lemma 3.3 as a
hypothesis; `theorem_9_2` does not. -/

namespace MahlerEquations.ArticleI

@[inherit_doc opening_series_relations] alias abstract_statement := opening_series_relations
@[inherit_doc smooth_exponent_series_transcendental] alias introduction_value := smooth_exponent_series_transcendental
@[inherit_doc functional_rank_eq_class_rank] alias functional_rank := functional_rank_eq_class_rank
@[inherit_doc rank_preservation] alias theorem_A := rank_preservation
@[inherit_doc valuation_weights_rank_and_ideal] alias theorem_B := valuation_weights_rank_and_ideal
@[inherit_doc valuation_polynomials_rank] alias corollary_1_1 := valuation_polynomials_rank
@[inherit_doc valuation_monomials_algebraicIndependent] alias corollary_1_1_monomials := valuation_monomials_algebraicIndependent
@[inherit_doc smooth_lambert_sums_algebraicIndependent] alias corollary_1_2 := smooth_lambert_sums_algebraicIndependent
@[inherit_doc smooth_lambert_sums_one_half] alias corollary_1_2_half := smooth_lambert_sums_one_half
@[inherit_doc exists_symbols] alias symbols_of_list := exists_symbols
@[inherit_doc symbols_functional_rank] alias theorem_2_1_a := symbols_functional_rank
@[inherit_doc symbols_values_of_pisot_salem] alias theorem_2_1_b := symbols_values_of_pisot_salem
@[inherit_doc symbols_values_at_common_place] alias theorem_2_1_c := symbols_values_at_common_place
@[inherit_doc symbols_values_of_two_prime_faces] alias theorem_2_8 := symbols_values_of_two_prime_faces
@[inherit_doc zero_estimate_of_fixed_list] alias theorem_5_1 := zero_estimate_of_fixed_list
@[inherit_doc symbols_values_of_strict_cover] alias theorem_6_3 := symbols_values_of_strict_cover
@[inherit_doc lower_bound_of_strict_cover] alias theorem_8_1_cover := lower_bound_of_strict_cover
@[inherit_doc lower_bound_of_two_prime_faces] alias theorem_8_1_face := lower_bound_of_two_prime_faces
@[inherit_doc lower_bound_of_common_prime] alias common_prime := lower_bound_of_common_prime
@[inherit_doc rank_preservation_of_finite_trace] alias theorem_9_2_introduction := rank_preservation_of_finite_trace
@[inherit_doc finite_trace_values_and_bound] alias theorem_9_2_ac := finite_trace_values_and_bound
@[inherit_doc finite_trace_linear_bound] alias theorem_9_2_b := finite_trace_linear_bound
@[inherit_doc polynomial_seed_values] alias theorem_14_1 := polynomial_seed_values
@[inherit_doc polynomial_seed_lower_bound] alias theorem_14_1_measure := polynomial_seed_lower_bound
@[inherit_doc three_prime_series_transcendental] alias series_after_14_1 := three_prime_series_transcendental
@[inherit_doc polynomial_seed_values_at_place] alias corollary_14_4 := polynomial_seed_values_at_place
@[inherit_doc polynomial_seed_lower_bound_at_place] alias corollary_14_4_measure := polynomial_seed_lower_bound_at_place
@[inherit_doc valuation_weights_at_place] alias corollary_15_4 := valuation_weights_at_place
@[inherit_doc common_place_of_contracting_place] alias corollary_17_3 := common_place_of_contracting_place
@[inherit_doc rank_preservation_case_one] alias theorem_A_1 := rank_preservation_case_one
@[inherit_doc rank_preservation_case_two] alias theorem_A_2 := rank_preservation_case_two
@[inherit_doc rank_preservation_case_three] alias theorem_A_3 := rank_preservation_case_three
@[inherit_doc infinite_prime_sets] alias corollary_1_3 := infinite_prime_sets
@[inherit_doc finite_trace_three_assertions] alias theorem_9_2 := finite_trace_three_assertions
@[inherit_doc band_independence_at_place] alias theorem_10_1_independence := band_independence_at_place

end MahlerEquations.ArticleI
