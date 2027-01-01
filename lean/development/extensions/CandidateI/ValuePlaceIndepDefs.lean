import CandidateI.ValuePlaceDefs

/-!
# Corollary 15.4 (`valfinite`): the interface between the bound and the conclusion

`IntegralIndependentAt Ω` is the statement of `I6B.integral_independent` over `φ : K →+* Ω`.
It is proved for the evaluation field of every finite place in `CandidateI.ValuePlaceIndep`
(`integralIndependentAt_finite`), which `CandidateI.ValuePlaceMain` uses for Corollary 15.4.
-/

noncomputable section
namespace CandidateI.ValuePlace
open ArticleI I6B I6B.Elim MvPolynomial
open scoped Classical

/-- The statement of `I6B.integral_independent` over `φ : K →+* Ω`. -/
def IntegralIndependentAt (Ω : Type) [NormedField Ω] [CompleteSpace Ω] : Prop :=
  ∀ {S : Alphabet} {M b D : ℕ} {e : S → ℕ} {I : Type} [Fintype I] {α : K}
    (φ : K →+* Ω) (a : I → Weight S M b D), Bases S → 2 ≤ S.card → 0 < M → 0 < b →
    Normal S M e → Independent (fun i => (a i).seq) → (∀ i, Integral (a i)) →
    PDisc φ α → ∀ x : I → Ω, PValues φ (series a) α x →
    @AlgebraicIndependent I K Ω x _ _ φ.toAlgebra

end CandidateI.ValuePlace
