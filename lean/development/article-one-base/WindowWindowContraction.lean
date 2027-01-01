import WindowSignedReading
import WindowRawContraction

/-! Contract the finite signed polynomial with the product of the
actual local projections. Its coefficients are read before any
specialization or integer clearing. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients
set_option maxHeartbeats 1500000

variable {X Y U π : Type} [Fintype U]
variable {P₀ : MvPolynomial (X ⊕ Y) ℚ} {m₀ : P₀.support}
variable {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {positions : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}

private theorem rayMonomial_evalComplex (m : (X ⊕ Y) →₀ ℕ) (z : X ⊕ Y → ℂ) :
    MvPolynomial.aeval z (rayMonomial m) = ∏ j : RayCopy m, z (.inr j.1) := by
  rw [rayMonomial,map_prod]
  simp

/-- All sample cutoffs can vary with the tags, provided each row is
read as a function at its own coordinate of the sample tuple. -/
theorem contractWindowPolynomial
    (z : X ⊕ Y → ℂ) (N : (MixedCopy m₀.val → U) → ℕ)
    (s : (MixedCopy m₀.val → U) → SlotSpec (MixedCopy m₀.val) π positions)
    (weights : MixedCopy m₀.val → U → ℂ)
    (entry : ∀ m : P₀.support, MixedCopy m₀.val → MixedCopy m.val → U → ℂ)
    (localRead : ∀ (b : MixedCopy m₀.val → U) (m : P₀.support)
      (j : MixedCopy m₀.val) (i : MixedCopy m.val),
        embed (rowEntry (e := e) (N := N b) (H := H) (P := P) (s b) j i) =
          entry m j i (b j)) :
    (∑ b : MixedCopy m₀.val → U, (∏ j, weights j (b j)) *
        MvPolynomial.aeval z (windowPolarPolynomial (H := H) (P := P) e (s b) P₀ (N b))) =
      ∑ m : P₀.support, ((P₀.coeff m.val:ℚ):ℂ) * (∏ i : RayCopy m.val, z (.inr i.1)) *
        ∑ σ : MixedCopy m₀.val ≃ MixedCopy m.val, ∏ j, ∑ b, weights j b * entry m j (σ j) b := by
  let f (m : P₀.support) : ℂ := ((P₀.coeff m.val:ℚ):ℂ) * ∏ i : RayCopy m.val, z (.inr i.1)
  have read (b : MixedCopy m₀.val → U) :
      MvPolynomial.aeval z (windowPolarPolynomial (H := H) (P := P) e (s b) P₀ (N b)) =
        ∑ m : P₀.support, f m * ∑ σ : MixedCopy m₀.val ≃ MixedCopy m.val,
          ∏ j, entry m j (σ j) (b j) := by
    rw [windowPolarPolynomial,map_sum]
    apply sum_congr rfl
    intro m _
    rw [map_smul,Algebra.smul_def,rayMonomial_evalComplex,map_mul,
      ← IsScalarTower.algebraMap_apply ℚ K ℂ,polarizedMonomial,map_sum]
    have readRow (j : MixedCopy m₀.val) (i : MixedCopy m.val) :
        (algebraMap K ℂ) (rowEntry (e := e) (N := N b) (H := H) (P := P) (s b) j i) =
          entry m j i (b j) := localRead b m j i
    simp_rw [map_prod,readRow]
    unfold f
    have cast (q : ℚ) : algebraMap ℚ ℂ q = (q:ℂ) := by rfl
    rw [cast]
    rw [mul_right_comm]
    congr 1
    apply sum_congr (by ext; simp)
    intro k _
    apply prod_congr (by ext; simp)
    intro _ _
    rfl
  have move (b : MixedCopy m₀.val → U) :
      (∏ j, weights j (b j)) *
        MvPolynomial.aeval z (windowPolarPolynomial (H := H) (P := P) e (s b) P₀ (N b)) =
        ∑ m : P₀.support, f m * ((∏ j, weights j (b j)) *
          ∑ σ : MixedCopy m₀.val ≃ MixedCopy m.val, ∏ j, entry m j (σ j) (b j)) := by
    rw [read,mul_sum]
    apply sum_congr rfl
    intro m _
    exact mul_left_comm _ _ _
  simp_rw [move]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [← mul_sum]
  congr 1
  have contractor := ArticleI.Grid.contract weights
    (fun (σ : MixedCopy m₀.val ≃ MixedCopy m.val) j b => entry m j (σ j) b) (fun _ => 1)
  simp only [one_mul] at contractor
  refine Eq.trans ?_ contractor
  apply sum_congr (by ext; simp)
  intro _ _
  rfl

/-- The conductor contraction keeps only the unshifted row entries
from the chosen seed types. The original signed polynomial and
its ray monomials remain unchanged. -/
theorem contractWindowConductors
    (label : X → IntegralSeedLabel) (top : WindowTop label P₀ m₀)
    (z : X ⊕ Y → ℂ) (N : (MixedCopy m₀.val → U) → ℕ)
    (s : (MixedCopy m₀.val → U) → SlotSpec (MixedCopy m₀.val) π positions)
    (weights : MixedCopy m₀.val → U → ℂ)
    (entry : ∀ m : P₀.support, MixedCopy m₀.val → MixedCopy m.val → U → ℂ)
    (row : MixedCopy m₀.val → X → ℂ)
    (localRead : ∀ (b : MixedCopy m₀.val → U) (m : P₀.support)
      (j : MixedCopy m₀.val) (i : MixedCopy m.val),
        embed (rowEntry (e := e) (N := N b) (H := H) (P := P) (s b) j i) =
          entry m j i (b j))
    (regular : ∀ (m : P₀.support) (j : MixedCopy m₀.val) (i : MixedCopy m.val),
      (∑ b, weights j b * entry m j i b) ≠ 0 →
        (label j.1 ≠ .impulse ↔ label i.1 ≠ .impulse))
    (monotone : ∀ (m : P₀.support) (j : MixedCopy m₀.val) (i : MixedCopy m.val),
      (∑ b, weights j b * entry m j i b) ≠ 0 →
        conductorOfCopy label m₀.val j ≤ conductorOfCopy label m.val i)
    (equal : ∀ (m : P₀.support) (j : MixedCopy m₀.val) (i : MixedCopy m.val),
      conductorOfCopy label m₀.val j = conductorOfCopy label m.val i →
      (∑ b, weights j b * entry m j i b) = if label j.1 = label i.1 then row j i.1 else 0) :
    (∑ b : MixedCopy m₀.val → U, (∏ j, weights j (b j)) *
        MvPolynomial.aeval z (windowPolarPolynomial (H := H) (P := P) e (s b) P₀ (N b))) =
      ∑ m : P₀.support, ((P₀.coeff m.val:ℚ):ℂ) * (∏ i : RayCopy m.val, z (.inr i.1)) *
        ∑ σ : MixedCopy m₀.val ≃ MixedCopy m.val,
          ∏ j, if label j.1 = label (σ j).1 then row j (σ j).1 else 0 := by
  rw [contractWindowPolynomial z N s weights entry localRead]
  apply sum_congr rfl
  intro m _
  congr 1
  apply sum_congr rfl
  intro σ _
  exact termConductorRecovery label top m σ _ _ (fun j => regular m j (σ j))
    (fun j => monotone m j (σ j)) (fun j => equal m j (σ j))

end ArticleI.Manuscript.WindowRawArrays
