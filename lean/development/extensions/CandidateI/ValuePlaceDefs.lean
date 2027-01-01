import ArticleOne.BAllZeros
import ArticleOne.I4DescensoSpecialization

/-!
# Corollary 15.4 (`valfinite`): shared definitions

Common definitions for the two halves of the formal proof of Corollary 15.4 (Theorem B at a
finite place). The field `Ω` is a complete normed field and `φ : K →+* Ω` is the embedding of
the coefficient field; at a place of a number field `E` as in `CandidateI.Thin.FinalStatement`,
`Ω = I4Descenso.evaluationField v`.

* `PValues φ f α y`: the φ-version of `ArticleI.Values` (each `y i` is the sum of the series
  `f i` at `φ α` in `Ω`).
* `PDisc φ α`: the φ-version of `ArticleI.InDisc`.
* `AllZerosAt Ω`: the statement of `I6B.all_zeros` with `InDisc α` replaced by `PDisc φ α`,
  `Values` by `PValues φ` and `embed` by `φ`; the conclusion is unchanged except that the
  vanishing at the roots `r ^ m = α` is stated in `Ω`.
* `IntegerRelationAt Ω`: the statement of `I6B.integer_relation` over `φ`.
-/

noncomputable section
namespace CandidateI.ValuePlace
open ArticleI I6B I6B.Elim MvPolynomial
open scoped Classical

/-- The φ-version of `ArticleI.Values`. -/
def PValues {Ω : Type} [NormedField Ω] {ι : Type} (φ : K →+* Ω) (f : ι → Series) (α : K)
    (y : ι → Ω) : Prop :=
  ∀ i, HasSum (I4Descenso.Specialization.term φ (f i) (φ α)) (y i)

/-- The φ-version of `ArticleI.InDisc`. -/
def PDisc {Ω : Type} [NormedField Ω] (φ : K →+* Ω) (α : K) : Prop :=
  α ≠ 0 ∧ ‖φ α‖ < 1

/-- The statement of `I6B.all_zeros` over `φ : K →+* Ω`. -/
def AllZerosAt (Ω : Type) [NormedField Ω] [CompleteSpace Ω] : Prop :=
  ∀ {S : Alphabet} {M b D l C F U : ℕ} {e : S → ℕ} {I : Type} [Fintype I] {α : K}
    (φ : K →+* Ω) (a : I → Weight S M b D), Bases S → 0 < M → 0 < b →
    Normal S M e → Independent (fun i => (a i).seq) →
    (∀ i, Integral (a i)) → (∀ i, (a i).massBound ≤ C) →
    0 < l → ∀ t : List S, (∀ i, Periodic (chain D l (a i).seq t)) →
    PDisc φ α → ∀ Λ : Lattice α, 0 < F →
    ∀ {P : MvPolynomial I K}, P ≠ 0 → (∀ s, smallInt U (P.coeff s)) →
    ∀ x : I → Ω, PValues φ (series a) α x → P.eval₂ φ x = 0 → ∀ N : ℕ,
    let R := factor D l t*N
    let L := modulus S M R
    let J := (inner S N).card
    ∃ (k : ℕ) (v : Fin k → Weight S L b D) (Q : ZPoly (Fin k)),
      let d := ySize Λ F P.totalDegree k
      let H := testHeight Λ F N J M b D C R L k P U
      k ≤ Fintype.card I * (band S N (factor D l t)).card ∧
      (∀ j, ∃ i, ∃ r ∈ band S N (factor D l t), (v j).seq = liftSeq r (a i).seq) ∧
      Q ≠ 0 ∧ Q.totalDegree ≤ d ∧ (∀ s, (Q.coeff s).natDegree ≤ H) ∧
      (∀ s n, smallInt (2^(J/F+1)) ((Q.coeff s).coeff n)) ∧
      (1 + (testSeries v Q).order ≤
        (↑((H+1)*2^((contactPoly S).eval (k+d+b*(D+1)+Nat.log 2 (2*L)))) : ℕ∞)) ∧
      ∀ m ∈ inner S N, ∀ r : K, r^m = α → ∀ y : Fin k → Ω, PValues φ (series v) r y →
        (fiber r Q).eval₂ φ y = 0

/-- The statement of `I6B.integer_relation` over `φ : K →+* Ω`, with `Ω` a `K`-algebra
through `φ`. -/
def IntegerRelationAt (Ω : Type) [NormedField Ω] : Prop :=
  ∀ {I : Type} (φ : K →+* Ω) (x : I → Ω),
    ¬ @AlgebraicIndependent I K Ω x _ _ φ.toAlgebra →
    ∃ P : MvPolynomial I ℤ, P ≠ 0 ∧ (map (Int.castRingHom K) P).eval₂ φ x = 0

end CandidateI.ValuePlace
