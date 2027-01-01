import WindowTensorRecovery
import WindowWindowContraction
import WindowSampleBounds

/-! Reconstruction of a fixed rational ray coordinate from the
actual normalized polar polynomials, with dependent row labels. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y : Type} [Fintype Y] {P₀ : MvPolynomial (X ⊕ Y) ℚ}
variable {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m₀ : P₀.support}
variable {U π : Type} [Fintype U]

def rayCoordinate (P₀ : MvPolynomial (X ⊕ Y) ℚ) (m₀ : P₀.support) : MvPolynomial Y ℚ :=
  ∑ m : P₀.support,
    MvPolynomial.monomial (Finsupp.comapDomain Sum.inr m.val Sum.inr_injective.injOn)
      (P₀.coeff m.val * ∑ σ : MixedCopy m₀.val ≃ MixedCopy m.val,
        if ∀ j, (σ j).1 = j.1 then (1:ℚ) else 0)

theorem rayCoordinate_ne_zero (z : X ⊕ Y → ℂ) (ai : AlgebraicIndependent ℚ (z ∘ Sum.inr)) :
    MvPolynomial.aeval (z ∘ Sum.inr) (rayCoordinate P₀ m₀) ≠ 0 :=
  fixedRayCoordinateNonzero (P := P₀) m₀ _ ai

theorem recoverWindowCoordinate (label : X → IntegralSeedLabel) (top : WindowTop label P₀ m₀)
    (z : X ⊕ Y → ℂ) (T : MixedCopy m₀.val → Type) [∀ j, Fintype (T j)]
    (pos : (∀ j, T j) → Finset π)
    (N : (∀ j, T j) → (MixedCopy m₀.val → U) → ℕ)
    (s : ∀ t : (∀ j, T j), (MixedCopy m₀.val → U) → SlotSpec (MixedCopy m₀.val) π (pos t))
    (H : (∀ j, T j) → π → ℕ) (P : (∀ j, T j) → π → Polynomial ℤ)
    (localWeight : (∀ j, T j) → MixedCopy m₀.val → U → ℂ)
    (invRow : ∀ j, T j → ℂ) (row : ∀ j, T j → X → ℂ)
    (dual : ∀ j i, label j.1 = label i →
      (∑ t, invRow j t*row j t i) = if i = j.1 then 1 else 0)
    (entry : (∀ j, T j) → ∀ m : P₀.support, MixedCopy m₀.val → MixedCopy m.val → U → ℂ)
    (read : ∀ t (b : MixedCopy m₀.val → U) (m : P₀.support)
      (j : MixedCopy m₀.val) (i : MixedCopy m.val),
        embed (rowEntry (e := e) (N := N t b) (H := H t) (P := P t) (s t b) j i) =
          entry t m j i (b j))
    (regular : ∀ t (m : P₀.support) (j : MixedCopy m₀.val) (i : MixedCopy m.val),
      (∑ b, localWeight t j b * entry t m j i b) ≠ 0 →
        (label j.1 ≠ .impulse ↔ label i.1 ≠ .impulse))
    (monotone : ∀ t (m : P₀.support) (j : MixedCopy m₀.val) (i : MixedCopy m.val),
      (∑ b, localWeight t j b * entry t m j i b) ≠ 0 →
        conductorOfCopy label m₀.val j ≤ conductorOfCopy label m.val i)
    (equal : ∀ t (m : P₀.support) (j : MixedCopy m₀.val) (i : MixedCopy m.val),
      conductorOfCopy label m₀.val j = conductorOfCopy label m.val i →
      (∑ b, localWeight t j b * entry t m j i b) =
        if label j.1 = label i.1 then row j (t j) i.1 else 0) :
    (∑ t : ∀ j, T j, (∏ j, invRow j (t j)) *
      ∑ b : MixedCopy m₀.val → U, (∏ j, localWeight t j (b j)) *
        MvPolynomial.aeval z (windowPolarPolynomial (H := H t) (P := P t) e (s t b) P₀ (N t b))) =
      MvPolynomial.aeval (z ∘ Sum.inr) (rayCoordinate P₀ m₀) := by
  have work (t : ∀ j, T j) := contractWindowConductors
    (e := e) (H := H t) (P := P t) label top z (N t) (s t) (localWeight t)
      (entry t) (fun j => row j (t j)) (read t) (regular t) (monotone t) (equal t)
  simp_rw [work]
  exact inverseRowsRecoverTensor m₀ label (z ∘ Sum.inr) T row invRow dual

end ArticleI.Manuscript.WindowRawArrays
