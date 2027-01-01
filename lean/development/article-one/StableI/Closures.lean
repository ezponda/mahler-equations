import ArticleOne.Endpoints
import ArticleOne.I4DispersaR4Consumer
import ArticleOne.I4BaseReduced
import ArticleOne.I4DispersaOrderResult
import ArticleOne.I4DispersaLogInput
import ArticleOne.I4DispersaLogGap
import ArticleOne.I4DescensoAllPlaces
import ArticleOne.I4DescensoRationalGrowth
import ArticleOne.Subspace103
import EvertseRationalDescent

/-!
# Closed forms of Article I statements that took a proved input as a premise

The historical development states several results of Article I-R8 with Matveev's
lower bound (`I4ExternalInputs.MatveevRealQ`) or Theorem A(3) (`I4Base.A3`) as
an explicit hypothesis. `Port103` (`ArticleOne/Endpoints.lean`) discharges both:
`Port103.realQ` from `Matveev.matveev_real` (lean-matveev-theorem) and
`Port103.third : I4Base.A3`. It already closes `scalar`, `sparse`, `measure`,
`euler`, `ordinary`, `lift`, `homogeneous` and `opening`. This file closes the
remaining consumers in the same way. Each statement is the historical statement
with the premise removed (by construction, `type_of%`, where the premise comes
first), or, for `sparseGap`, the printed form of the gap.

Three other proved inputs are used in the same way: the logarithmic input
`I4Dispersa.LogInput` from Matveev's theorem (`logInput_fromMatveevQ`), the
auxiliary models `I4Descenso.auxiliarySupply`, and the rational `p`-adic
subspace theorem `Check103.rational`, derived from the subspace provider
`w546447.w765667`.

| Declaration | Historical statement | Article I-R8 |
|---|---|---|
| `pascalRectangle` | `I4Dispersa.R4.pascalRectangle` | Corollary (rectangle), §15 |
| `pascalCube` | `I4Dispersa.R4.pascalCube` | the box of side ten on `2, 3, 5` |
| `jointPure` | `I4Dispersa.R4.jointPure` | Corollary (jointpure) |
| `sparsePascalAtTwoThirds` | `I4Dispersa.R4.sparsePascalAtTwoThirds` | the value at `2/3` |
| `scalarSpecializes` | `I4Base.scalarSpecializes` | specialization of scalar translates |
| `sparseOrder` | `I4Dispersa.sparseOrder` | Lemma 13.3 (sparse contact), eventually in `H` |
| `sparseGap` | `I4Dispersa.gapsFromLogs` | the gap (sp:gap) of §13 |
| `commonPlace` | `I4Descenso.commonPlace` | the common place in the proof of 2.1(c), §12.2 |
| `primitiveBandFiniteness` | `ArticleI.Manuscript.primitiveBandFinitenessOfSubspace` | input (a) of §3 (Evertse) |
| `thirdVarying` | `I4Base.varyingPolynomial` | Theorem A(3), the bases varying with the series |
| `functionalVarying` | `I4R4Final.functional` | the functional statement of Theorem 2.1(a) for a list whose series have their own sets of primes |

`thirdVarying` and `functionalVarying` remove no premise: they remove a restriction.
`thirdVarying` isolates
Theorem A(3) as printed, with Matveev's theorem as its only deep input. The historical
form `Port103.opening` states the three alternatives of Theorem A together, so its
proof also contains A(2) and reaches the subspace theorem. `I4R4Final.functional`
fixes one set of primes for the whole list; `functionalVarying` takes the union of the
sets (`I4Base.commonAlphabet`), as the paper does.

These are Article I results and use the subspace provider and Matveev's theorem
where their historical proofs do; none of them is part of the provider-free
target `StableI.Face`.
-/

namespace StableI.Closed
open ArticleI I4Base

theorem pascalRectangle {S : Alphabet} :
    type_of% (@I4Dispersa.R4.pascalRectangle S Port103.realQ) :=
  @I4Dispersa.R4.pascalRectangle S Port103.realQ

theorem pascalCube : type_of% (@I4Dispersa.R4.pascalCube Port103.realQ) :=
  @I4Dispersa.R4.pascalCube Port103.realQ

theorem jointPure : type_of% (@I4Dispersa.R4.jointPure Port103.realQ) :=
  @I4Dispersa.R4.jointPure Port103.realQ

theorem sparsePascalAtTwoThirds :
    type_of% (@I4Dispersa.R4.sparsePascalAtTwoThirds Port103.realQ) :=
  @I4Dispersa.R4.sparsePascalAtTwoThirds Port103.realQ

theorem scalarSpecializes {S : Alphabet} {D P : MvPolynomial S K} {f : Series} :
    type_of% (@I4Base.scalarSpecializes S D P f Port103.third) :=
  @I4Base.scalarSpecializes S D P f Port103.third

theorem sparseOrder {S : Alphabet} {p₀ : ℕ} (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S) :
    type_of% (I4Dispersa.sparseOrder hs hp out (I4Dispersa.logInput_fromMatveevQ
      (I4ExternalInputs.matveevQ_of_realQ Port103.realQ) hs)) :=
  I4Dispersa.sparseOrder hs hp out (I4Dispersa.logInput_fromMatveevQ
    (I4ExternalInputs.matveevQ_of_realQ Port103.realQ) hs)

/-- The gap (sp:gap): there is `C ≥ 1`, depending only on `S`, such that for all large
`T`, distinct exponent vectors of weight at most `T` (integers of `M_S` at most `e^T`)
have logarithms at distance at least `T^{-C}`, and the integers themselves at distance at
least `max · T^{-C}`. -/
theorem sparseGap {S : Alphabet} (hs : PrimeSet S) :
    ∃ C : ℕ, 1 ≤ C ∧ ∃ Y : ℝ, I4Dispersa.SmoothGaps S C Y := by
  obtain ⟨A, X, ha, logs⟩ :=
    I4Dispersa.logInput_fromMatveevQ (I4ExternalInputs.matveevQ_of_realQ Port103.realQ) hs
  exact ⟨⌈2 * A⌉₊ + 1, Nat.le_add_left 1 _, max X (Real.exp 1),
    I4Dispersa.gapsFromLogs hs logs ha (Nat.le_ceil _) le_rfl⟩

open NumberField in
theorem commonPlace {K₀ : Type} [Field K₀] [NumberField K₀] (r : I4Descenso.PlaceRealization K₀)
    (j : K₀ →+* ArticleI.K) (α : K₀) (ne : α ≠ 0) (v₀ : InfinitePlace K₀) (initial : v₀ α < 1)
    (σ : (v : I4Descenso.Place K₀) → ArticleI.K →+* I4Descenso.evaluationField v)
    (restriction : ∀ v, (σ v).comp j = (r.inclusion v).comp (I4Descenso.completionEmbedding v)) :
    type_of% (I4Descenso.commonPlace r j α ne v₀ initial σ restriction I4Descenso.auxiliarySupply) :=
  I4Descenso.commonPlace r j α ne v₀ initial σ restriction I4Descenso.auxiliarySupply

/-- Theorem A(3) of Article I-R8: for a list whose members solve Mahler equations with
polynomial right-hand sides, each in its own set of prime bases, rank and ideal of the
values at any `x` with `0 < |x| < 1` agree with those of the functions. -/
theorem thirdVarying {I : Type} [Fintype I] {x : K} (hx : InDisc x) (g : I → Series)
    (h : ∀ i, ∃ T, PolynomialSolution T (g i)) : Conclusion g x :=
  varyingPolynomial Port103.third hx g h

/-- Functional part of Theorem 2.1(a) of Article I-R8 (and of the abstract): for a list of
solutions, each with its own set of prime bases, the transcendence degree over `K(z)`
equals the rank modulo rational functions, and the relations are generated by the
affine ones. -/
theorem functionalVarying {I : Type} [Fintype I] (f : I → Series)
    (h : ∀ i, ∃ T, SolutionOn T (f i)) :
    R1.functionalDegree f = (classRank f : Cardinal) ∧ FunctionalRelations f := by
  obtain ⟨S, hs, sol⟩ := commonAlphabet f h
  exact I4R4Final.functional S hs I f sol

theorem primitiveBandFiniteness (S : Alphabet) (hs : PrimeSet S) (n : ℕ) :
    ArticleI.Manuscript.PrimitiveBandFiniteness S (Fin n) :=
  ArticleI.Manuscript.primitiveBandFinitenessOfSubspace Check103.rational S hs n

end StableI.Closed
