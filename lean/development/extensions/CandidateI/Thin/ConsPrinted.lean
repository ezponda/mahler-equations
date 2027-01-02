import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.NamedCompositions
import CandidateI.Thin.ConsMain

/-!
# Corollaries `liftdegree` and `homlift` (2.5, 2.6) with the four printed cases

Article I, `papers/I/operators.tex`, Corollaries `liftdegree` and `homlift`: the presentation lifts
at every `α` with `0 < |α| < 1` (given complex embedding) in each of the printed cases: the
hypothesis of Theorem A(1), the marked points (`mark`), polynomial solutions (Theorem A(3)), the
hypothesis of Theorem `thin` (finite trace at a prime). The
`CandidateI.NamedCompositions.liftdegree_printed` and `homlift_printed` take the last case as
`SublistsSpecialize f α`; here it is the finite trace of the list (`FiniteTraceFamily`), through
`Cons.sublistsSpecialize_thin_case` (Theorem `thin` (a), `thin_ac_proved`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial I4Base I4Base.Run102
open scoped Classical Polynomial

namespace CandidateI.Thin.Cons
noncomputable section

variable {I : Type}

/-- **The hypothesis of Theorem `thin` on a family**: `f_i = F_{A_i}` for a list of regular
symbols over a set of primes `S` whose trace at some prime `p` is finite. -/
def FiniteTraceFamily (f : I → Series) : Prop :=
  ∃ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (A : I → L → RowRing S),
    (∀ i l, RegularOperator S (A i l)) ∧ (∀ i, f i = I4Base.Operators.action hs (A i)) ∧
    ∃ p : ℕ, p.Prime ∧ (CandidateI.Thin.Final.trace A p).Finite

theorem sublists_of_finiteTrace {f : I → Series} (h : FiniteTraceFamily f) {a : K}
    (ha : InDisc a) : CandidateI.Lifts.SublistsSpecialize f a := by
  obtain ⟨S, hs, L, A, reg, hf, p, hp, fin⟩ := h
  obtain rfl : f = fun i => I4Base.Operators.action hs (A i) := funext hf
  exact sublistsSpecialize_thin_case hs A reg hp fin ha

variable [Fintype I]

/-- **Corollary 2.5 (`liftdegree`)**, the four printed cases. -/
theorem liftdegree_cases [ExternalInput.Evertse] [ExternalInput.Logarithms] (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (J : Type) (fin : Fintype J) (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ a (ha : InDisc a), (CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark a e) ∨
        (∀ i, ∃ S, PolynomialSolution S (f i)) ∨ FiniteTraceFamily f) →
        B.LiftsAt a ha := by
  obtain ⟨J, inst, B, h⟩ := CandidateI.NamedCompositions.liftdegree_printed f hf
  refine ⟨J, inst, B, fun a ha hyp => h a ha ?_⟩
  rcases hyp with two | mark | poly | ft
  · exact Or.inl two
  · exact Or.inr (Or.inl mark)
  · exact Or.inr (Or.inr (Or.inl poly))
  · exact Or.inr (Or.inr (Or.inr (sublists_of_finiteTrace ft ha)))

/-- **Corollary 2.6 (`homlift`)**, the four printed cases. -/
theorem homlift_cases [ExternalInput.Evertse] [ExternalInput.Logarithms] (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i))
    (a : K) (ha : InDisc a)
    (hyp : CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark a e) ∨
      (∀ i, ∃ S, PolynomialSolution S (f i)) ∨ FiniteTraceFamily f)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : eval₂Hom embed (fun j => j.elim 1 (fun i => Disc.value embed (f i) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) K[X], Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom (fun j => j.elim 1 f) Q = 0 := by
  refine CandidateI.NamedCompositions.homlift_printed f hf a ha ?_ P d hom rel
  rcases hyp with two | mark | poly | ft
  · exact Or.inl two
  · exact Or.inr (Or.inl mark)
  · exact Or.inr (Or.inr (Or.inl poly))
  · exact Or.inr (Or.inr (Or.inr (sublists_of_finiteTrace ft ha)))

end
end CandidateI.Thin.Cons
