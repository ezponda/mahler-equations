import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.PrincipalNotation
import CandidateI.PrincipalFamily
import CandidateI.OnePlaceFinite
import CandidateI.ValuePlaceMain
import CandidateI.LambertForm
import CandidateI.SmoothSeries
import CandidateI.ShiftsPrinted
import CandidateI.CommonPrime
import CandidateI.Thin.FinalMain
import CandidateI.SparsePlaceCorollary
import ArticleOne.I6bA2Marked
import ArticleOne.I4ContactoFixedOrderByGrlex
import ArticleOne.BArticle
import ArticleOne.BInfinite
import ArticleOne.I4BaseMain
import ArticleOne.I4BaseMainPlace
import ArticleOne.Endpoints
import StableI.Closures

/-!
# The principal theorems of Article I, in one file

Each theorem below restates a result of the article, with its number, name and label, in the
order of the article: abstract, introduction, then by number. The proofs only call the development.
To check a statement, compare it with the PDF; the proofs need not be read. In the comments of each
theorem:

* "Uses:" names the external input of the paper that the proof reaches: input (a), Evertse's
  theorem, or input (b), linear forms in logarithms (both in Section 3), or none.
* "Difference:" marks each point where the formal statement is not literally the printed one.

**External inputs.** Input (a) is the instance argument `[ExternalInput.Evertse]`, and input (b) is `[ExternalInput.Logarithms]`
(`MahlerEquations/ArticleI/ExternalInputs.lean`: two classes whose only field is the published statement). A theorem without these
arguments uses neither. `PublishedInputs.lean`, in the same folder, gives the same theorems with the published statement as an ordinary
hypothesis.

**Theorem 9.2 (b)** is stated here from Lemma 3.3, which is a hypothesis. From input (a) it is `finite_trace_theorem` in `Results.lean`, which has
the three assertions of the theorem, and `finite_trace_linear_bound_of_evertse` in `PublishedInputs.lean`.

**Not restated in this file:** Theorems 10.1 (`descent`) and 13.4 (`scalarcells`), Corollary 8.3
(`twodirections`), the results of Section 16, and the second assertion of Corollary 17.3
(`singleorbit`). Of the lemmas, propositions and other corollaries of the article, only the ones in
the next list are here.

## The statements

* `abstract_statement`: Abstract, first paragraph.
* `introduction_value`: Section 1.3, transcendence of `∑ (2/3)^{2^a 3^b}`.
* `functional_rank`: Section 1, "Functional rank", every finite list in `𝓕`.
* `theorem_A`: Theorem A (`toc:rank`).
* `theorem_B`: Theorem B (`valrank`).
* `corollary_1_1`, `corollary_1_1_monomials`: Corollary 1.1 (`valuation`).
* `corollary_1_2`, `corollary_1_2_half`: Corollary 1.2 (`smoothlambert`).
* `symbols_of_list`: Lemma 3.1 (`seed`), existence, for a list: every finite list in `𝓕` is a list
  `F_{B_i}`. (Uniqueness: `I4Base.PrimitiveSeeds.action_injective`.)
* `theorem_2_1_a`, `theorem_2_1_b`, `theorem_2_1_c`: Theorem 2.1 (a), (b), (c) (`main`).
* `theorem_2_8`: Theorem 2.8 (`face`).
* `theorem_5_1`: Theorem 5.1 (`fixedorder`).
* `theorem_6_3`: Theorem 6.3 (`paircones`).
* `theorem_8_1_cover`, `theorem_8_1_face`: Theorem 8.1 (`localbound`), its two cases.
* `common_prime`: Section 8, the bound with one common prime (`commonprime`).
* `theorem_9_2_introduction`: Theorem 9.2 as stated in the introduction, for `f_i ∈ 𝓕`.
* `theorem_9_2_ac`, `theorem_9_2_b`: Theorem 9.2 (`thin`), (a) and (c), and (b).
* `theorem_14_1`, `theorem_14_1_measure`: Theorem 14.1 (`sp:t`), values and lower bound.
* `series_after_14_1`: the series displayed after Theorem 14.1.
* `corollary_14_4`, `corollary_14_4_measure`: Corollary 14.4 (`sp:finite`), values and lower bound.
* `corollary_15_4`: Corollary 15.4 (`valfinite`), Theorem B at a contracting place.
* `corollary_17_3`: Corollary 17.3 (`singleorbit`), first assertion.

## How to read the statements

`α`, `β` are elements of `K`, `B` is a list of symbols, `t` is the size of the finite type `I`.
* `aeval y P` is `P(y)`; `RingHom.ker (aeval y)` is the ideal of all relations over `K` among the
  `y_i`.
* `IntermediateField.adjoin K (Set.range y)` is `K(y_1, …, y_t)`, and `Algebra.trdeg K` its
  transcendence degree over `K`.
* `let _ := φ.toAlgebra` makes the target of `φ` a `K`-algebra through `φ`; after it, the two items
  above are read in that target.
* `Submodule.span K (Set.range v)` is the span of `v_1, …, v_t`, `Module.finrank` its dimension.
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

Files `ArticleOne/…` and `src/…` belong to the stable project, `CandidateI/…` to this layer. The
number after a file is the line of the definition.

Series and equations.
* `K`: the algebraic closure of `ℚ` in `ℂ`; `embed` is its inclusion in `ℂ`
  (`src/Exact/Targets.lean` 9).
* `Series`: `K[[z]]` (`src/Exact/Targets.lean` 10).
* `Alphabet`: a finite set `S` of natural numbers; `PrimeSet S`: its elements are primes
  (`src/Exact/Targets.lean` 30).
* `index S a`: the dilation `s(a) = ∏ p^{a_p}` (`src/Exact/Targets.lean` 32).
* `V d f`: `f(z^d)` (`src/Exact/Targets.lean` 34).
* `applyOp S P f`: `P((V_p)_{p ∈ S}) f` (`src/Exact/Targets.lean` 37).
* `AllowedRHS R`: `R` is a rational function, `R(0) = 0`, and its finite poles are roots of unity
  (`src/Exact/Targets.lean` 27).
* `cl f`: the class `[f]`, in `K[[z]]` modulo the power series that are rational functions
  (`src/Exact/Targets.lean` 59).
* `RegularValue f α k`: `f` is a rational function without pole at `0` or `α`, and `f(α) = k`
  (`src/Exact/Targets.lean` 66).
* `R1.functionalDegree f`: the transcendence degree of `K(z)(f_1, …, f_t)` over `K(z)`
  (`src/FunctionalRankR1.lean` 71).
* `widen h P`: `P` as a polynomial in the variables of a larger set of primes
  (`src/Exact/Operators.lean` 46).
* `Width.diffSpan P`: `L(P)`, the `ℚ`-span of the differences `a - b` of exponents of `P`
  (`CandidateI/Width.lean` 209).

Places and values.
* `Place E`: an infinite or finite place of the number field `E`
  (`ArticleOne/I4DescensoChart.lean` 8).
* `evaluationField v`: `ℂ`, or the completion of the algebraic closure of `E_v`. At a finite place
  the absolute value is Mathlib's, a fixed positive power of the one of the paper; `|α|_v < 1` and
  the bounds below, whose constants depend on `v`, have the same meaning for both
  (`ArticleOne/I4DescensoAllPlaces.lean` 11).
* `Absolute φ (φ α) f y`: `∑ φ([z^n] f) φ(α)^n` converges absolutely and its sum is `y`; that is,
  `y = f(α)` in the embedding `φ` (`ArticleOne/I4ContactoEval.lean` 9).
* `PlaceRealization F`: for each place `v` of `F` an isometric embedding `inclusion v` of the
  completion `F_v` in `evaluationField v` (`ArticleOne/I4DescensoAllPlaces.lean` 50).
* `completionEmbedding v`: `F → F_v`; at an infinite place the target is `ℂ`
  (`ArticleOne/I4DescensoCompletion.lean` 16).
* `haff R`: `h_aff(R)`, the absolute logarithmic height of the coefficients of `R` and `1`
  (`CandidateI/Thin/FinalStatement.lean` 136).
* `I4Dispersa.Printed.coefficientHouse A`: the largest modulus of a coefficient of `A` under any
  embedding of the field in `ℂ` (`ArticleOne/I4DispersaHouseMeasure.lean` 38).

Symbols (Section 2).
* `RowRing S`: `K[[X_p : p ∈ S]]` (`src/Exact/Rows.lean` 9).
* `RegularOperator S B`: `B = N/D` with polynomials `N`, `D` and `D(0) = 1`, that is, `B ∈ 𝓡`
  (`src/BandStatements.lean` 10).
* `Labels`: a finite set of seeds: `none` is `ι`, and `some h` is `Θ_{k,χ}` with `k = h.weight`
  and `χ = h.χ`, primitive of conductor `h.level` (`src/Exact/NormalForm.lean` 9).
* `action hS B`: `F_B` for a symbol `B = (B_Θ)`, `Θ ∈ L` (`ArticleOne/I4BaseOperators.lean` 9). The
  definition is indirect; `PrincipalFamily.action_coefficients` proves the printed formula:
  `[z^n] F_B = ∑_{Θ, a} [X^a]B_Θ · [z^n] Θ(z^{s(a)})`, a finite sum for each `n`.
* `expression S L A`: `F_A` for a vector `A` of polynomials, a finite sum of rational functions
  (`src/Exact/NormalForm.lean` 11).
* `Operators.polynomialRows S`: the polynomials, as a subspace of `K[[X]]`
  (`ArticleOne/I4BaseOperators.lean` 53).
* `Operators.symbolClass B`: the class `[B]` in `𝓠_S` (`ArticleOne/I4BaseOperators.lean` 71).
* `Operators.classRank B`: `dim_K ⟨[B_1], …, [B_t]⟩` in `𝓠_S`
  (`ArticleOne/I4BaseOperators.lean` 111).
* `idealForms B α`: the affine forms `∑ c_i Z_i - F_C(α)` with `C = ∑ c_i B_i` a vector of
  polynomials (`CandidateI/Thin/FinalStatement.lean` 109).
* `listSupport B`: the supported dilations: `s(a)` with `[X^a] B_{i,Θ} ≠ 0` for some `i`, `Θ`
  (`CandidateI/Thin/FinalStatement.lean` 57).
* `limitingSupport B`: `Λ`, the limit points of `x(s) = (ν_p(s) log p / log s)_p` as `s → ∞` in
  the support (`limitingSupport_eq`) (`CandidateI/Thin/FinalStatement.lean` 49).
* `trace B p`: `Λ_p = Λ ∩ {x_p = 0}`, and `Λ` if `p ∉ S`
  (`CandidateI/Thin/FinalStatement.lean` 53).
* `sumsAtMost N d`: the sums of at most `d` elements of `N`, with repetitions
  (`ArticleOne/I4ContactoDense.lean` 11).
* `Functional.formalMap`: `K[[z]] → E((z))` (`ArticleOne/I4BaseCoeffExtension.lean` 206).
* `CoeffExtension.rationalLaurent`: `E(z) → E((z))` (`ArticleOne/I4BaseCoeffExtension.lean` 139).
* `Functional.constMap`: `K → E(z)`, the constants (`ArticleOne/I4BaseCoeffExtension.lean` 195).

Valuation weights (Section 1).
* `I6B.Bases S`: the elements of `S` are pairwise coprime integers `≥ 2` (`ArticleOne/BWeights.lean`
  8).
* `I6B.Weight S M b D`: a weight (W): polynomials `A_{r,τ}` of degree at most `D`, `M, b ≥ 1`
  (`ArticleOne/BWeights.lean` 12).
* `a.seq n`: `a(n) = A_{n mod M, ν(n) mod b}(ν(n))` for `n ≥ 1`, and `0` for `n = 0`;
  `ν_g(n)` is the largest `j` with `g^j ∣ n`
  (`ArticleOne/BWeights.lean` 20).
* `I6B.Periodic u`: `u(n)`, `n ≥ 1`, is periodic; `I6B.periods` is the space of these sequences
  (`ArticleOne/BWeights.lean` 69).
* `I6B.complexDegree f`: the transcendence degree of `ℂ(z)(f_1, …, f_t)` over `ℂ(z)`
  (`ArticleOne/BRank.lean` 47).
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto I4Descenso MvPolynomial NumberField
open I4Base.Operators (action)
open CandidateI.PrincipalNotation
open CandidateI.Thin.Final (listSupport limitingSupport trace haff idealForms)
open scoped Classical IntermediateField ComplexConjugate

namespace CandidateI.Principal
noncomputable section

/-! ## The abstract and a value of the introduction -/

section Opening

/-- **Abstract, first paragraph.** `G(0) = 0` and `G(z) = z + G(z²) + G(z³)`. For every nonzero
algebraic `α` in the open unit disc, any two of `G(α)`, `G(α²)`, `G(α³)` are algebraically
independent, and the equation generates all relations among the three values: `X 0`, `X 1`, `X 2`
stand for `G(α)`, `G(α²)`, `G(α³)`. The equation is the one of formula (1) of the introduction.
Uses: none. -/
theorem abstract_statement :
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
  ⟨pascal_unique, fun _ zero eq => ⟨pascal_converges zero eq, fun _ nz lt =>
    pascalValues zero eq nz lt⟩⟩

/-- **Section 1.3** (paragraph "Relation to Mahler's method"): `f(2/3)` is transcendental, for
`f(z) = ∑_{a,b ≥ 0} z^{2^a 3^b}`.
Uses: none. -/
theorem introduction_value :
    Summable (fun ab : ℕ × ℕ => (2 / 3 : ℂ) ^ (2 ^ ab.1 * 3 ^ ab.2)) ∧
      Transcendental ℚ (∑' ab : ℕ × ℕ, (2 / 3 : ℂ) ^ (2 ^ ab.1 * 3 ^ ab.2)) := by
  obtain ⟨y, sum, -, tr⟩ := SmoothSeries.smooth_two_thirds
  exact ⟨sum.summable, sum.tsum_eq ▸ tr⟩

/-- **Section 1, "Functional rank"**: for every finite list in `𝓕`, without further hypotheses, the
transcendence degree of `K(z)(f_1, …, f_t)` over `K(z)` is the rank of the list. The `f_i` are given
by their equations, as in `theorem_A`.
Uses: none.
Difference: classes are taken in `K[[z]]` modulo rational functions, as in `theorem_A`. -/
theorem functional_rank {I : Type} [Fintype I]
    (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i) :
    R1.functionalDegree f =
      (Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) : Cardinal) :=
  PrincipalFamily.rankOfFamily S hS f R P hP hf hR equation

end Opening

/-! ## Theorem A -/

/-- **Theorem A** (Rank preservation at algebraic points; label `toc:rank`).
`P_i((V_p)_{p ∈ S_i}) f_i = R_i` with `f_i ∈ 𝓕`, `S = S_1 ∪ ⋯ ∪ S_t`. The space in (1) is
`L(P_1) + ⋯ + L(P_t) ⊂ ℚ^S`. The two equalities of the first part and the ideal are the last three
clauses; the first clause says that `y_i = f_i(α)`. In the second part nothing is assumed about `β`
in the complex embedding.
Uses: (1) none; (2) input (a); (3) input (b).
Difference: classes are taken in `K[[z]]` modulo rational functions, not in `K((z))/K(z)`, which
gives the same dimension for power series.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(β)`. -/
theorem theorem_A [ExternalInput.Evertse] [ExternalInput.Logarithms] {I : Type} [Fintype I]
    (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i) :
    -- first part: the given complex embedding
    (∀ α : K, α ≠ 0 → ‖embed α‖ < 1 →
      -- (1) two exponent directions
      (Module.finrank ℚ ↥(⨆ i, Width.diffSpan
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
    ((Module.finrank ℚ ↥(⨆ i, Width.diffSpan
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
            RegularValue (∑ i, c i • f i) β k ∧ Q = (∑ i, C (c i) * X i) - C k}) := by
  have hr (i : I) : AllowedRHS (applyOp (S i) (P i) (f i)) := (equation i).symm ▸ hR i
  have poly (h : ∀ i, ∃ Q : Polynomial K, R i = Q) (i : I) : ∃ T, PolynomialSolution T (f i) :=
    ⟨S i, hS i, hf i, P i, hP i, (h i).imp fun _ e => (equation i).trans e⟩
  refine ⟨fun α nz lt h => ?_, fun h β nz E _ _ v φ lt => ?_⟩
  · have main : Conclusion f α := by
      rcases h with one | ⟨e, he, int, others⟩ | three
      · exact A1.complexVarying S hS P hP hf hr one ⟨nz, lt⟩
      · exact I6bA2.atPowerCondition f ⟨nz, lt⟩ ⟨he, int, others⟩
          fun i => ⟨S i, hS i, hf i, P i, hP i, hr i⟩
      · exact StableI.Closed.thirdVarying ⟨nz, lt⟩ f (poly three)
    obtain ⟨⟨conv, y, vals, rank, ideal⟩, fun_rank⟩ := main
    exact ⟨y, fun i => absoluteOf (conv i) lt (vals i), rank.trans fun_rank.symm, fun_rank, ideal⟩
  · have main : (∀ i, Absolute φ (φ β) (f i) (values51 φ β f i)) ∧
        Specialization.RankAndIdeal φ f β (values51 φ β f) ∧
        R1.functionalDegree f = (classRank f : Cardinal) := by
      rcases h with one | three
      · obtain ⟨vals, bound, fun_rank⟩ :=
          Places.atPlaceVaryingValues S hS P hP hf hr one v φ nz lt
        exact ⟨vals, bound.1, fun_rank⟩
      · exact SparsePlace.thirdAtPlaceVarying (poly three) v φ nz lt
    exact ⟨_, main.1, main.2.1.1.trans main.2.2.symm, main.2.2, main.2.1.2⟩

/-! ## Theorem B and Corollaries 1.1 and 1.2 -/

section Valuations
variable {S : Alphabet} {I : Type} [Fintype I]

/-- **Theorem B** (Rank for valuation weights; label `valrank`). The weight `a_i` has modulus
`M i`, exponent modulus `b i` and polynomials of degree at most `D i`. The clause on
`R1.functionalDegree` is the sentence after the theorem: the middle term may be taken over `K(z)`.
Uses: none. -/
theorem theorem_B (hS : PrimeSet S) (M b D : I → ℕ) (a : ∀ i, I6B.Weight S (M i) (b i) (D i))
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
          P = (∑ i, C (c i) * X i) - C k} := by
  obtain ⟨conv, rank, degree, ideal⟩ := I6B.article_I_B hS a ⟨nz, lt⟩
  refine ⟨_, fun i => absoluteOf (conv i) lt ?_, rank.trans degree.symm, degree, ?_, ideal⟩
  · have h := (conv i (embed α) lt).of_norm.hasSum
    simpa only [term, PowerSeries.coeff_mk] using h
  · obtain ⟨m, c, d, v, hm, hc, e⟩ := I6B.common_masks a
    have same : (fun i => PowerSeries.mk (a i).seq) = I6B.series v :=
      funext fun i => congrArg PowerSeries.mk (e i).symm
    have K_z := I6B.functional_K v (I6B.prime_bases hS) hm hc
    have C_z := I6B.functional_B v (I6B.prime_bases hS) hm hc
    simp only [same]
    rw [K_z, C_z, I6B.class_rank v (I6B.prime_bases hS) hm hc]

/-- **Corollary 1.1** (Weighted valuations; label `valuation`), the formula. The sum of `u i` is
`Φ_{P_i}(α)`.
Uses: none. -/
theorem corollary_1_1 (hS : PrimeSet S) (P : I → MvPolynomial S K)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let u : I → ℕ → ℂ := fun i n => if n = 0 then 0 else
      embed (eval (fun p : S => (n.factorization p : K)) (P i)) * embed α ^ n
    (∀ i, Summable (u i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun i => ∑' n, u i n)) =
        ((Module.finrank K (Submodule.span K (insert 1 (Set.range P))) - 1 : ℕ) : Cardinal) :=
  ⟨fun i => PrincipalFamily.valuationSum hS (P i) nz lt, I6B.corollary_1_1 hS P ⟨nz, lt⟩⟩

/-- **Corollary 1.1** (Weighted valuations; label `valuation`), last sentence, in the form stated
after the corollary: all nonconstant monomials `∏ x_p^{e_p}` in all primes, together.
Uses: none. -/
theorem corollary_1_1_monomials (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let u : {e : ℕ →₀ ℕ // e ≠ 0 ∧ ∀ p ∈ e.support, p.Prime} → ℕ → ℂ := fun e n =>
      if n = 0 then 0 else embed (e.val.prod fun p k => (n.factorization p : K) ^ k) * embed α ^ n
    (∀ e, Summable (u e)) ∧ AlgebraicIndependent K fun e => ∑' n, u e n :=
  ⟨fun e => PrincipalFamily.monomialSum e.val e.property.2 nz lt, I6B.all_prime_monomials ⟨nz, lt⟩⟩

/-- **Corollary 1.2** (Lambert sums with restricted prime factors; label `smoothlambert`). The sum
of `u S` is `T_S(α)`; `Nat.factoredNumbers S` is `M_S`.
Uses: none. -/
theorem corollary_1_2 (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let u : {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, p.Prime} → ℕ → ℂ := fun S d =>
      if d ∈ Nat.factoredNumbers S.val then embed α ^ d / (1 - embed α ^ d) else 0
    (∀ S, Summable (u S)) ∧ AlgebraicIndependent K fun S => ∑' d, u S d :=
  ⟨fun S => PrincipalFamily.lambertSum S.val lt, LambertForm.smoothlambert_printed ⟨nz, lt⟩⟩

/-- **Corollary 1.2** (label `smoothlambert`), last sentence: `α = 1/2`.
Uses: none. -/
theorem corollary_1_2_half :
    let u : {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, p.Prime} → ℕ → ℝ := fun S d =>
      if d ∈ Nat.factoredNumbers S.val then 1 / ((2 : ℝ) ^ d - 1) else 0
    (∀ S, Summable (u S)) ∧ AlgebraicIndependent K fun S => ((∑' d, u S d : ℝ) : ℂ) :=
  ⟨fun S => PrincipalFamily.lambertSum_half S.val, LambertForm.smoothlambert_half⟩

end Valuations

/-! ## Theorem 2.1 -/

section Operators
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Lemma 3.1, existence** (Uniqueness of the seed expansion; label `seed`), for a list and over a
common alphabet: every finite list in `𝓕`, given by equations as in `theorem_A`, is a list `F_{B_i}` with
regular symbols over one finite set of primes `T`, which contains the primes of all the conductors. The rank of the
list is the rank of the classes of the symbols. So the theorems below on `F_{B_i}` apply to every
list in `𝓕`.
Uses: none. -/
theorem symbols_of_list
    (S : I → Alphabet) (hS : ∀ i, PrimeSet (S i))
    (f R : I → Series) (P : ∀ i, MvPolynomial (S i) K) (hP : ∀ i, P i ≠ 0)
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hR : ∀ i, AllowedRHS (R i))
    (equation : ∀ i, applyOp (S i) (P i) (f i) = R i) :
    ∃ (T : Alphabet) (hT : PrimeSet T) (L : Labels) (B : I → L → RowRing T),
      (∀ i, S i ⊆ T) ∧ (∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ T) ∧
      (∀ i j, RegularOperator T (B i j)) ∧ (∀ i, f i = action hT (B i)) ∧
      Module.finrank K (Submodule.span K (Set.range fun i => cl (f i))) = Operators.classRank B := by
  obtain ⟨T, hT, L, B, sub, conductors, reg, act⟩ :=
    PrincipalFamily.symbols S hS f R P hP hf hR equation
  refine ⟨T, hT, L, B, sub, conductors, reg, act, ?_⟩
  rw [funext act]
  exact Operators.actionRank hT B reg

/-- **Theorem 2.1 (a)** (Rank of a list of rational operators; label `main`). Functions, with
the ideal of relations. The base field is `E(z)` for any field `E ⊇ K`: `E = K` and `E = ℂ` are the two
cases of the paper. `F i` is `F_{B_i}` in `E((z))`, `A` is the polynomial vector `C` of the paper,
and `r` is the rational function `F_C`.
Uses: none. -/
theorem theorem_2_1_a (hS : PrimeSet S) (B : I → L → RowRing S)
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
  functionForms hS B reg E

/-- **Theorem 2.1 (b)** (Rank of a list of rational operators; label `main`). Pisot-Salem
condition (PS), with the ideal of relations. `(embed α)⁻¹ ^ e` is `β_e`.
Uses: input (a). -/
theorem theorem_2_1_b [ExternalInput.Evertse] (hS : PrimeSet S) (B : I → L → RowRing S)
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
  complexForm hS B reg lt (markedAtPoint α e ⟨⟨nz, lt⟩, he, integral, conjugates⟩ S I _
    (Operators.solutions hS B reg))

/-- **Theorem 2.1 (c)** (Rank of a list of rational operators; label `main`). One place for
all lists, with the ideal of relations. `r` is the realization of `ℚ(α)` at every place, and `σ v` is
the embedding of `K` at `v` that extends it. The place `v` is chosen before `S` and the list.
Uses: input (a).
Difference: `r` and `σ` are arbitrary at every place; the paper takes the given complex
realization at the initial place. -/
theorem theorem_2_1_c [ExternalInput.Evertse] (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1)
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
            Ideal.span (idealForms B α) := by
  have restrict (v) : (σ v).comp (pointInclusion α) =
      (r.inclusion v).comp (completionEmbedding v) := RingHom.ext (extends_r v)
  obtain ⟨v, small, ind⟩ := StableI.Closed.commonPlace r (pointInclusion α) (pointGenerator α)
    (fun z => nz (congrArg Subtype.val z)) (InfinitePlace.mk (embed.comp (pointInclusion α))) lt
    σ restrict
  have small' : ‖σ v α‖ < 1 := (norm_evaluationPoint r (restrict v) _).trans_lt small
  exact ⟨v, small', fun S hS L I _ B reg => ⟨_, Thin.Final.values_exist hS B reg (σ v) small',
    symbolForm hS (σ v) B reg (Specialization.rankAndIdeal (σ v) _
      (fun i => ⟨S, Operators.solutions hS B reg i⟩) α small' ind)⟩⟩

end Operators

/-! ## Theorem 2.8 -/

section Face
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Theorem 2.8** (Two-prime face criterion; label `face`). `Γ` is the constant `C` of the paper.
Uses: none.
Difference: nothing is assumed about the conductors of the seeds, which Section 2 of the paper
takes supported on `S`. -/
theorem theorem_2_8 (hS : PrimeSet S) (B : I → L → RowRing S)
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
  complexForm hS B reg lt (FacePrinted.face_printed hS ⟨nz, lt⟩ B reg (fun _ => rfl) hp hq ne hc hΓ
    b hb fun s h => support s ((support_mem B s).mp h))

end Face

/-! ## Theorem 5.1 -/

/-- **Theorem 5.1** (Order of contact; label `fixedorder`). The variable `none` is `z`, and
`some i` is `U_i`. The bound on the order contains `P(z, f(z)) ≠ 0`. The constant `C_d` is chosen
before `H` and `P`.
Uses: none. -/
theorem theorem_5_1 {S : Alphabet} (hS : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (independent : LinearIndependent K fun i => Operators.symbolClass (B i)) (d : ℕ) :
    ∃ C_d : ℕ, ∀ (H : ℕ) (P : MvPolynomial (Option I) K), P ≠ 0 →
      (∀ m ∈ P.support, m none ≤ H ∧ ∑ i, m (some i) ≤ d) →
      (aeval (fun o : Option I => o.elim PowerSeries.X fun i => action hS (B i)) P : Series).order
        ≤ (C_d * (H + 1) : ℕ) := by
  obtain ⟨C_d, h⟩ := fixedorderByGrlexMinors hS I _ (Operators.solutions hS B reg)
    (classes_independent hS B reg independent) d
  refine ⟨C_d, fun H P nz deg => ?_⟩
  obtain ⟨n, le, ne⟩ := h H P nz fun m hm => ⟨(deg m hm).1, by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    have := (deg m hm).2
    omega⟩
  have inputs : formalInputs (fun i => action hS (B i)) (fun _ => 0) =
      fun o : Option I => o.elim PowerSeries.X fun i => action hS (B i) := by
    funext o
    cases o <;> simp [formalInputs]
  rw [inputs] at ne
  exact (PowerSeries.order_le n ne).trans (by exact_mod_cast le)

/-! ## Theorems 6.3 and 8.1, and the bound with one common prime -/

section Supports
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Theorem 6.3** (Strict cover criterion; label `paircones`). The first part is the display
(shifts) of Section 6 with `H = exp M`, `G = M²`; `N` is the set `𝓝`, and `sumsAtMost N d` is
`𝓣_d`. The constant `c₀` does not depend on `d` or `J`. `∑ p, b i p` is `‖b_i‖₁`.
Uses: input (a).
Difference: `conductors` states as a hypothesis the convention of Section 2 of the paper, which
enlarges `S` to contain the primes dividing every conductor used. By `symbols_of_list` every list in
`𝓕` has symbols that satisfy it. -/
theorem theorem_6_3 [ExternalInput.Evertse] (hS : PrimeSet S) (B : I → L → RowRing S)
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
          Ideal.span (idealForms B α) := by
  obtain ⟨shifts, values⟩ := ShiftsPrinted.paircones_full (f := fun i => action hS (B i)) hS B reg
    (fun _ => rfl) (fun l h e => conductors h (e ▸ l.property)) hb hb₁ strict
    fun x h => cover x ((limit_mem B x).mp h)
  refine ⟨⟨Effective.density (3 ^ Fintype.card ι), by unfold Effective.density; positivity,
    fun d J => ?_⟩,
    fun α nz lt => complexForm hS B reg lt (values α ⟨nz, lt⟩)⟩
  rw [support_set] at shifts
  obtain ⟨M₀, h⟩ := Filter.eventually_atTop.mp (shifts d ⌈J⌉₊)
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨𝓔, range, card, apart⟩ := h M hM
  have sums := ShiftsPrinted.sumsAtMost_mono (larger B M J) d
  exact ⟨𝓔, range, card, fun x y ⟨j, hj, t, ht, ex⟩ ⟨k, hk, w, hw, ey⟩ =>
    apart x y ⟨j, hj, t, sums ht, ex⟩ ⟨k, hk, w, sums hw, ey⟩⟩

/-- **Theorem 8.1, under the support condition of Theorem 6.3** (Lower bounds at a prescribed place;
label `localbound`).
Uses: input (a).
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: `conductors` is a hypothesis, as in `theorem_6_3`. -/
theorem theorem_8_1_cover [ExternalInput.Evertse] (hS : PrimeSet S) (B : I → L → RowRing S)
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
        h₀ ≤ h → Real.exp (-(C₁ * h)) ≤ ‖eval₂Hom (Int.castRingHom _) y R‖ := by
  obtain ⟨vals, rank, bound⟩ := PairconesPrinted.strictLocal_printed
    (f := fun i => action hS (B i)) hS B reg (fun _ => rfl)
    (fun l h e => conductors h (e ▸ l.property)) hb hb₁ strict
    (fun x h => cover x ((limit_mem B x).mp h)) v φ nz lt
  obtain ⟨r, i⟩ := symbolForm hS φ B reg rank
  rw [← Thin.Final.idealForms_eq hS B reg α] at bound
  exact ⟨_, vals, r, i, bound⟩

/-- **Theorem 8.1, under the support condition of Theorem 2.8** (Lower bounds at a prescribed place;
label `localbound`). `Real.log 3 / Real.log 2` is `log₂ 3`, so the last exponent is the `a` of the
paper.
Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: nothing is assumed about the conductors of the seeds, as in `theorem_2_8`. -/
theorem theorem_8_1_face (hS : PrimeSet S) (B : I → L → RowRing S)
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
          (1 + 1 / (Real.log 3 / Real.log 2 - 1))))) ≤ ‖eval₂Hom (Int.castRingHom _) y R‖ := by
  obtain ⟨vals, rank, bound⟩ := FacePrinted.faceLocal_printed hS v φ nz lt B reg (fun _ => rfl)
    hp hq ne hc hΓ b hb fun s h => support s ((support_mem B s).mp h)
  obtain ⟨r, i⟩ := symbolForm hS φ B reg rank
  rw [← Thin.Final.idealForms_eq hS B reg α] at bound
  exact ⟨_, vals, r, i, bound⟩

/-- **One common prime** (paragraph of Section 8; label `commonprime`): every supported dilation
satisfies condition (ii) of Theorem 2.8 for the same `p`. `Γ` is the constant `C` of the paper.
Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: `R(y) ≠ 0` is a separate clause, because `0⁻¹ = 0` in Lean. -/
theorem common_prime (hS : PrimeSet S) (B : I → L → RowRing S)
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
          Real.posLog ‖eval₂Hom (φ.comp (algebraMap E₀ K)) y R‖⁻¹ ≤ C * (1 + haff R) := by
  obtain ⟨vals, ⟨_, bound⟩, partA, partB⟩ := CommonPrime.commonPrime_printed_mem hS v φ nz lt B reg
    (fun _ => rfl) hp hc fun s h => support s ((support_mem B s).mp h)
  rw [← Thin.Final.idealForms_eq hS B reg α] at bound
  exact ⟨_, vals, partA.1, partA.2, bound, partB⟩

end Supports

/-! ## Theorem 9.2 -/

section FiniteTrace
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Theorem 9.2 as stated in the introduction** (Finite trace of the limiting support): the
conclusions of Theorem A for `f_i ∈ 𝓕`, given by equations as in `theorem_A`. The limiting support of the list is defined by
symbols `B_i` with `f_i = F_{B_i}`. The first clause says that such symbols exist. The second holds
for any choice of them, so it does not need Lemma 9.1, by which the trace does not depend on the
choice.
Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: classes are taken in `K[[z]]` modulo rational functions, as in `theorem_A`. -/
theorem theorem_9_2_introduction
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
            RegularValue (∑ i, c i • f i) α k ∧ Q = (∑ i, C (c i) * X i) - C k} := by
  have rank := PrincipalFamily.rankOfFamily S hS f R P hP hf hR equation
  refine ⟨?_, fun T hT L B reg act p hp finite_trace α nz E _ _ v φ lt => ?_⟩
  · obtain ⟨T, hT, L, B, -, -, reg, act⟩ :=
      PrincipalFamily.symbols S hS f R P hP hf hR equation
    exact ⟨T, hT, L, B, reg, act⟩
  · have main : (∀ i, Absolute φ (φ α) (f i) (values51 φ α f i)) ∧
        Specialization.RankAndIdeal φ f α (values51 φ α f) := by
      rw [show f = fun i => action hT (B i) from funext act]
      exact PrincipalFamily.finiteTrace hT B reg p hp finite_trace α nz v φ lt
    exact ⟨_, main.1, main.2.1.trans rank.symm, rank, main.2.2⟩

/-- **Theorem 9.2 (a), (c)** (Finite trace of the limiting support; label `thin`), for a list of symbols.
Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: `R(y) ≠ 0` is a separate clause, because `0⁻¹ = 0` in Lean. -/
theorem theorem_9_2_ac (hS : PrimeSet S) (B : I → L → RowRing S)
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
  ⟨_, Thin.Final.values_exist hS B reg φ lt,
    Thin.Final.thin_ac_proved S hS L I B reg p hp finite_trace E v φ α nz lt _
      (Thin.Final.values_exist hS B reg φ lt)⟩

/-- **Theorem 9.2 (b)** (Finite trace of the limiting support; label `thin`), from Lemma 3.3
(Minimal sums; label `ev`).
Uses: input (a), only through the hypothesis `lemma_ev`.
Difference: Lemma 3.3 is a hypothesis of this theorem; the paper proves it from input (a). The theorem
from input (a) is `MahlerEquations.ArticleI.finite_trace_linear_bound_of_evertse`.
Difference: the place and the clause `R(y) ≠ 0` are as in `theorem_9_2_ac`. -/
theorem theorem_9_2_b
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
  ⟨_, Thin.Final.values_exist hS B reg φ lt,
    (Thin.Final.thin_of_ev lemma_ev S hS L I B reg p hp finite_trace E v φ α nz lt _
      (Thin.Final.values_exist hS B reg φ lt)).2.1⟩

end FiniteTrace

/-! ## Theorem 14.1 and Corollary 14.4 -/

section Sparse
variable {S : Alphabet} {I : Type} [Fintype I]

/-- **Theorem 14.1** (Values for polynomial right-hand sides; label `sp:t`), rank and relations.
`ξ i = β_i + F_{B_i}(α)`, and `u i` is the series of `F_{B_i}(α)`.
Uses: input (b). -/
theorem theorem_14_1 [ExternalInput.Logarithms] (hS : PrimeSet S) (B : I → RowRing S) (reg : ∀ i, RegularOperator S (B i))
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
  ⟨fun i => PrincipalFamily.symbolSum hS embed (reg i) lt, Port103.sparse hS B reg ⟨nz, lt⟩ β⟩

/-- **Theorem 14.1** (label `sp:t`), the lower bound (label `sp:measure`). `C` and `δ` are chosen
before the degree `u`. `independent` says that the classes of the `B_i` modulo polynomials are
independent over `E`.
Uses: input (b).
Difference: `A(ξ) ≠ 0` is a separate clause, because `log 0 = 0` in Lean.
Difference: `E` is a number field with any embedding `τ` in `ℂ`, not only the given one. -/
theorem theorem_14_1_measure [ExternalInput.Logarithms] (hS : PrimeSet S) (E : Type) [Field E] [NumberField E]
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
          Real.log ‖eval₂Hom (τ.comp (algebraMap (𝓞 E) E)) ξ A‖ := by
  refine ⟨fun i => ?_,
    I4Dispersa.R4.measureOfRegularRows Port103.realQ hS B reg independent τ α nz lt β⟩
  obtain ⟨j, rfl⟩ := PrincipalFamily.factor τ
  exact PrincipalFamily.symbolSum_field hS j embed (reg i) lt

/-- **The series displayed after Theorem 14.1** (Section 14), the value at `2/3` of the solution of
`G(z) = z + G(z²) + G(z³) + G(z⁵)`: its sum is transcendental. The quotient of factorials is an
integer. That the sum is this value is `CandidateI.PascalTriple.pascal_two_thirds_triples`.
Uses: input (b). -/
theorem series_after_14_1 [ExternalInput.Logarithms] :
    Summable (fun t : ℕ × ℕ × ℕ =>
      (((t.1 + t.2.1 + t.2.2).factorial /
        (t.1.factorial * t.2.1.factorial * t.2.2.factorial) : ℕ) : ℂ) *
        (2 / 3 : ℂ) ^ (2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2)) ∧
    Transcendental K (∑' t : ℕ × ℕ × ℕ,
      (((t.1 + t.2.1 + t.2.2).factorial /
        (t.1.factorial * t.2.1.factorial * t.2.2.factorial) : ℕ) : ℂ) *
        (2 / 3 : ℂ) ^ (2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2)) :=
  ⟨PascalTriple.pascal_two_thirds_triples.summable, PascalTriple.triples_transcendental⟩

/-- **Corollary 14.4** (Polynomial right-hand sides at contracting places; label `sp:finite`),
rank and relations.
Uses: input (b).
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`. -/
theorem corollary_14_4 [ExternalInput.Logarithms] (hS : PrimeSet S) (B : I → RowRing S) (reg : ∀ i, RegularOperator S (B i))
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
  ⟨fun i => PrincipalFamily.symbolSum hS φ (reg i) lt, SparsePlace.seedAtPlace hS B reg v φ nz lt β⟩

/-- **Corollary 14.4** (label `sp:finite`), the lower bound of Theorem 14.1 at a contracting place.
The data lie in the number field `E ⊂ K`.
Uses: input (b).
Difference: `A(ξ) ≠ 0` is a separate clause, because `log 0 = 0` in Lean.
Difference: the contracting place may belong to any number field `E₁`; the paper has `ℚ(α)`. -/
theorem corollary_14_4_measure [ExternalInput.Logarithms] (hS : PrimeSet S) (E : IntermediateField ℚ K) [NumberField E]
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
  ⟨fun i => PrincipalFamily.symbolSum_field hS (algebraMap E K) φ (reg i) lt,
    SparsePlace.measureAtPlace hS v φ E B reg independent nz lt β⟩

end Sparse

/-! ## Corollaries 15.4 and 17.3 -/

/-- **Corollary 15.4** (Valuation weights at a finite place; label `valfinite`): the rank and the
ideal of Theorem B at a contracting place. The weights are as in `theorem_B`. The set `S` consists
of pairwise coprime integers `≥ 2`, as in Corollary 15.1 (`coprimebases`); a finite set of primes is
a case (`I6B.prime_bases`).
Uses: none.
Difference: the place may belong to any number field `E`; the paper has `E = ℚ(α)`. It may also be
infinite, which gives the rank and ideal of Theorem B for pairwise coprime bases. -/
theorem corollary_15_4 {S : Alphabet} {I : Type} [Fintype I] (hS : I6B.Bases S) (M b D : I → ℕ)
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
  ValuePlace.corollary_15_4 hS M b D a α nz E v φ lt

/-- **Corollary 17.3** (A single orbit; label `singleorbit`), first assertion: the conclusion of
Theorem 2.1 (c) for every nonzero `α` with a contracting place `v₀`, finite or infinite. Nothing is
assumed about the complex conjugates of `α`. The other data are as in `theorem_2_1_c`; the place `v`
is chosen before `S` and the list. With the rank in `functional_rank` and `symbols_of_list`, this is
the sentence of the abstract on one place for all lists.
Uses: input (a).
Difference: `r` and `σ` are arbitrary at every place, as in `theorem_2_1_c`. -/
theorem corollary_17_3 [ExternalInput.Evertse] (α : K) (nz : α ≠ 0)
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
  OnePlace.onePlace_printed α nz r σ extends_r v₀ lt

end
end CandidateI.Principal
