import CandidateI.PrincipalNotation
import TwoBases

/-!
# Remark 2.9 (`coprimei`): coprime bases in condition (i)

Article I, Section 2 (`operators.tex`, lines 399 to 415). The two primes of the face in Theorem 2.8
are replaced by coprime integers `b, b' > 1`: if every supported dilation is `w b^r b'^k` with
`1 ≤ w ≤ C`, the conclusions of Theorem 8.1 hold as under the condition of Theorem 2.8, at every
contracting place, and in particular those of Theorem 2.8 at the given complex embedding.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto I4Descenso MvPolynomial
open I4Base.Operators (action)
open CandidateI.PrincipalNotation
open CandidateI.Thin.Final (listSupport idealForms)
open scoped Classical

noncomputable section
namespace CandidateI.Printed

variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Remark 2.9 (`coprimei`).** Let `b, b' > 1` be coprime integers, not necessarily prime, and
suppose that every supported dilation of the list has the form `s = w b^r b'^k`, `1 ≤ w ≤ C`. Then
the rank, the affine ideal and the lower bound of Theorem 8.1 hold as under the condition of
Theorem 2.8, at every contracting place of every nonzero algebraic `α`.
Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`. -/
theorem coprime_bases (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (b b' : ℕ) (hb : 1 < b) (hb' : 1 < b') (coprime : b.Coprime b') (C : ℝ)
    (support : ∀ s ∈ listSupport B, ∃ w r k : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ C ∧ s = w * b ^ r * b' ^ k)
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
  have sol := FacePrinted.solutions_of_symbols hS B reg fun i => (rfl : action hS (B i) = _)
  obtain ⟨D, N, one, hDN⟩ := Operators.commonVector B reg
  have cover := BetaI.TwoBases.supportOfTranslates (p := b) (q := b') (Nat.succ_pos ⌊C⌋₊)
    (allow := Effective.support fun i =>
      FacePrinted.data hS (B i) D (N i) one (hDN i) (rfl : action hS (B i) = _))
    fun t ht => by
      have mem : FacePrinted.PrintedSupport B t := ht
      obtain ⟨w, r, k, -, wC, eq⟩ := support t ((support_mem B t).mp mem)
      exact ⟨w, r, k, (Nat.le_floor wC).trans (Nat.le_succ _), eq⟩
  have h : I4Contacto.Angles.FaceLocalBound φ (fun i => action hS (B i)) α :=
    BetaI.TwoBases.faceLocalAtPlace hS sol v φ nz lt hb hb' coprime _ cover
  obtain ⟨rank, bound⟩ := h
  obtain ⟨r, i⟩ := symbolForm hS φ B reg rank
  rw [← Thin.Final.idealForms_eq hS B reg α] at bound
  exact ⟨_, fun i => ⟨hasValues51 hS sol φ lt i, Specialization.converges φ (sol i) (φ α) lt⟩,
    r, i, bound⟩

/-- **Remark 2.9, "including the complex one"**: the conclusions of Theorem 2.8 at every algebraic
`0 < |α| < 1` in the given complex embedding.
Uses: none. -/
theorem coprime_bases_complex (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (b b' : ℕ) (hb : 1 < b) (hb' : 1 < b') (coprime : b.Coprime b') (C : ℝ)
    (support : ∀ s ∈ listSupport B, ∃ w r k : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ C ∧ s = w * b ^ r * b' ^ k)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom = Ideal.span (idealForms B α) := by
  have sol := FacePrinted.solutions_of_symbols hS B reg fun i => (rfl : action hS (B i) = _)
  obtain ⟨D, N, one, hDN⟩ := Operators.commonVector B reg
  have cover := BetaI.TwoBases.supportOfTranslates (p := b) (q := b') (Nat.succ_pos ⌊C⌋₊)
    (allow := Effective.support fun i =>
      FacePrinted.data hS (B i) D (N i) one (hDN i) (rfl : action hS (B i) = _))
    fun t ht => by
      have mem : FacePrinted.PrintedSupport B t := ht
      obtain ⟨w, r, k, -, wC, eq⟩ := support t ((support_mem B t).mp mem)
      exact ⟨w, r, k, (Nat.le_floor wC).trans (Nat.le_succ _), eq⟩
  exact complexForm hS B reg lt
    (BetaI.TwoBases.specializes hS sol ⟨nz, lt⟩ hb hb' coprime _ cover)

end CandidateI.Printed
