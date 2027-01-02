import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Lifts
import CandidateI.PowersCases
import ArticleOne.I4R4Final
import ArticleOne.I4DispersaR4Consumer
import ArticleOne.Endpoints

/-!
# Compositions of existing results under the printed names

Each theorem here only combines declarations that already exist; nothing new is
proved about series.

* `thirdClosed`: the hypothesis `CandidateI.PowersCases.ThirdAtEmbeddingHypothesis`
  from `Transport104.thirdAtEmbedding` (Theorem A(3) at a complex embedding, closed
  through input (b)). `firstpowers_iota_closed`: Corollary 16.2
  (`firstpowers`), case iota, without that hypothesis.
* `sublists_of_opening`: every finite sublist specializes under the stable opening
  cases (`I4Base.OpeningCases`: `|S| ≤ 2`, `α = 1/b`, polynomial right-hand sides,
  through `I4R4Final.opening Port103.realQ`) or under (mark) (`I4Base.markedAtPoint`).
  `sublists_of_theoremA`: the same for the three conditions of Theorem A as printed
  in Article I (two directions, (mark), polynomial right-hand sides).
* `liftdegree_printed`, `homlift_printed`: Corollaries 2.5 and 2.6 for every point
  that satisfies a hypothesis of Theorem A, or `SublistsSpecialize f α` (the
  conclusion of Theorem `thin` used by the printed proofs; not derived here).
* `pascalTwoThirds`: transcendence of `G_{2,3,5}(2/3)`, with the bound of Matveev
  supplied by `Port103.realQ`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial I4Base I4Base.Run102
open scoped Classical Polynomial

namespace CandidateI.NamedCompositions

/-- Theorem A(3) at a complex embedding (`Transport104.thirdAtEmbedding`, closed through
input (b)) gives `ThirdAtEmbeddingHypothesis`. -/
theorem thirdClosed [ExternalInput.Logarithms] : CandidateI.PowersCases.ThirdAtEmbeddingHypothesis := by
  intro T hT σ α hα lt J _ f sol
  exact (Transport104.thirdAtEmbedding hT σ hα lt f sol).2.1

/-- **Corollary 16.2 (`firstpowers`), case iota**: `CandidateI.PowersCases.firstpowers_iota`
with its hypothesis `third` supplied by `thirdClosed`. -/
theorem firstpowers_iota_closed [ExternalInput.Logarithms] {S : Alphabet} {Λ : Labels} :
    type_of% (@CandidateI.PowersCases.firstpowers_iota S Λ thirdClosed) :=
  @CandidateI.PowersCases.firstpowers_iota S Λ thirdClosed

variable {I : Type} [Fintype I]

omit [Fintype I] in
/-- The series of a list lie in one alphabet, the union of theirs. -/
theorem common (f : I → Series) [Fintype I] (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ S : Alphabet, ∀ i, SolutionOn S (f i) := by
  choose T hT using hf
  let S := Finset.univ.biUnion T
  have hs : PrimeSet S := unionPrime T (fun i => (hT i).1)
  refine ⟨S, fun i => ?_⟩
  obtain ⟨hp, z, P, nz, rhs⟩ := hT i
  have sub : T i ⊆ S := Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
  exact ⟨hs, z, _, widenNe sub nz, by rw [widenAction hp hs sub P z]; exact rhs⟩

omit [Fintype I] in
/-- Under a stable opening case or under (mark), every finite sublist specializes at `a`
(`I4R4Final.opening Port103.realQ`, `I4Base.markedAtPoint`). -/
theorem sublists_of_opening [ExternalInput.Evertse] [ExternalInput.Logarithms] (f : I → Series) [Fintype I] (hf : ∀ i, ∃ S, SolutionOn S (f i))
    {a : K} (ha : InDisc a) (h : OpeningCases f a ∨ ∃ e, printedMark a e) :
    CandidateI.Lifts.SublistsSpecialize f a := by
  intro J _ b
  rcases h with cases | ⟨e, mark⟩
  · refine (I4R4Final.opening Port103.realQ J (f ∘ b) a ha (fun j => hf (b j)) ?_).1
    rcases cases with ⟨S, hs, sz, h⟩ | hb | poly
    · exact Or.inl ⟨S, hs, sz, fun j => h (b j)⟩
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr fun j => poly (b j))
  · obtain ⟨S, sol⟩ := common f hf
    exact markedAtPoint a e mark S J (f ∘ b) (fun j => sol (b j))

omit [Fintype I] in
/-- **The three conditions of Theorem A as printed** (two exponent directions, in the form
`CandidateI.Lifts.TwoDirections`; (mark); polynomial right-hand sides): every finite sublist
specializes at `a`. -/
theorem sublists_of_theoremA [ExternalInput.Evertse] [ExternalInput.Logarithms] (f : I → Series) [Fintype I] (hf : ∀ i, ∃ S, SolutionOn S (f i))
    {a : K} (ha : InDisc a)
    (h : CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark a e) ∨
      ∀ i, ∃ S, PolynomialSolution S (f i)) :
    CandidateI.Lifts.SublistsSpecialize f a := by
  rcases h with two | mark | poly
  · exact CandidateI.Lifts.sublistsSpecialize_of_two two ha
  · exact sublists_of_opening f hf ha (Or.inr mark)
  · exact sublists_of_opening f hf ha (Or.inl (Or.inr (Or.inr poly)))

/-- **Corollary 2.5 (`liftdegree`)**, hypotheses of Theorem A as printed, or the conclusion of
Theorem `thin` on sublists (`SublistsSpecialize`, not derived here). One presentation, chosen
before the point, lifts every relation at every such `α` (`B.LiftsAt`: the lift
`P(X + r(α) - r(z))`). -/
theorem liftdegree_printed [ExternalInput.Evertse] [ExternalInput.Logarithms] (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (J : Type) (fin : Fintype J) (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ a (ha : InDisc a), (CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark a e) ∨
        (∀ i, ∃ S, PolynomialSolution S (f i)) ∨ CandidateI.Lifts.SublistsSpecialize f a) →
        B.LiftsAt a ha := by
  obtain ⟨J, inst, B, h⟩ := CandidateI.Lifts.liftdegree_of_sublists f hf
  refine ⟨J, inst, B, fun a ha hyp => h a ha ?_⟩
  rcases hyp with two | mark | poly | sub
  · exact sublists_of_theoremA f hf ha (Or.inl two)
  · exact sublists_of_theoremA f hf ha (Or.inr (Or.inl mark))
  · exact sublists_of_theoremA f hf ha (Or.inr (Or.inr poly))
  · exact sub

/-- **Corollary 2.6 (`homlift`)**, same hypotheses as `liftdegree_printed`. -/
theorem homlift_printed [ExternalInput.Evertse] [ExternalInput.Logarithms] (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i))
    (a : K) (ha : InDisc a)
    (hyp : CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark a e) ∨
      (∀ i, ∃ S, PolynomialSolution S (f i)) ∨ CandidateI.Lifts.SublistsSpecialize f a)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : eval₂Hom embed (fun j => j.elim 1 (fun i => Disc.value embed (f i) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) K[X], Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom (fun j => j.elim 1 f) Q = 0 := by
  have spec : CandidateI.Lifts.SublistsSpecialize f a := by
    rcases hyp with two | mark | poly | sub
    · exact sublists_of_theoremA f hf ha (Or.inl two)
    · exact sublists_of_theoremA f hf ha (Or.inr (Or.inl mark))
    · exact sublists_of_theoremA f hf ha (Or.inr (Or.inr poly))
    · exact sub
  exact CandidateI.Lifts.homlift_of_sublists f hf a ha spec P d hom rel

/-- **`G_{2,3,5}(2/3)` is transcendental** (the germ of the three-prime Pascal series
`I4Dispersa.sparsePascalSeries threePrimes`, `G(z) = z + G(z^2) + G(z^3) + G(z^5)`, at `2/3`
in the given complex embedding): `I4Dispersa.R4.sparsePascalAtTwoThirds Port103.realQ`. -/
theorem pascalTwoThirds [ExternalInput.Logarithms] :
    Transcendental K (germ (I4Dispersa.sparsePascalSeries I4Dispersa.threePrimes) (embed (2/3))) :=
  I4Dispersa.R4.sparsePascalAtTwoThirds Port103.realQ

end CandidateI.NamedCompositions
