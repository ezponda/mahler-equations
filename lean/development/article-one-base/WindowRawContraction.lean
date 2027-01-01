import WindowRawTop
import GridEndpoint

/-! Conductors are compared after projection of each slot. On a
top monomial a strict decrease in any projected conductor forces
the whole contraction to vanish. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y : Type} {P : MvPolynomial (X ⊕ Y) ℚ}
variable (label : X → IntegralSeedLabel) {top : P.support}

private theorem eq_of_ordered_conductors {I : Type} [Fintype I] (f g : I → ℕ)
    (pointwise : ∀ i, f i ≤ g i) (sumBound : ∑ i, g i ≤ ∑ i, f i) :
    ∀ i, f i = g i := by
  intro i
  exact le_antisymm (pointwise i) (by
    by_contra! h
    exact (sum_lt_sum (fun j _ => pointwise j) ⟨i,mem_univ _,h⟩).not_ge sumBound)

/-- For each permutation the product of the recovered rows is either
the unshifted product of exactly the prescribed seed types or zero.
A missing seed, changed order or lowered conductor cannot introduce
a new contribution to the chosen tensor coordinate. -/
theorem termConductorRecovery (key : WindowTop label P top) (m : P.support) (σ : MixedCopy top.val ≃ MixedCopy m.val)
    (read row : MixedCopy top.val → ℂ)
    (regular : ∀ j, read j ≠ 0 →
      (label j.1 ≠ .impulse ↔ label (σ j).1 ≠ .impulse))
    (monotone : ∀ j, read j ≠ 0 →
      conductorOfCopy label top.val j ≤ conductorOfCopy label m.val (σ j))
    (atEqual : ∀ j, conductorOfCopy label top.val j = conductorOfCopy label m.val (σ j) →
      read j = if label j.1 = label (σ j).1 then row j else 0) :
    (∏ j, read j) = ∏ j, if label j.1 = label (σ j).1 then row j else 0 := by
  by_cases types : ∀ j, label j.1 = label (σ j).1
  · apply prod_congr rfl
    intro j _
    apply atEqual
    simp [conductorOfCopy,types j]
  · have rightZero : (∏ j, if label j.1 = label (σ j).1 then row j else 0) = 0 := by
      push Not at types
      obtain ⟨j,hj⟩ := types
      exact prod_eq_zero (mem_univ j) (if_neg hj)
    rw [rightZero]
    by_contra nz
    have readNZ (j : MixedCopy top.val) : read j ≠ 0 :=
      fun z => nz (prod_eq_zero (mem_univ j) z)
    have cards : Fintype.card (MixedCopy m.val) = Fintype.card (MixedCopy top.val) :=
      Fintype.card_congr σ.symm
    let eqv := Equiv.subtypeEquiv σ (p := fun j => label j.1 ≠ .impulse)
      (q := fun j => label j.1 ≠ .impulse) (fun j => regular j (readNZ j))
    have rCard : (regularCopies label m.val).card = (regularCopies label top.val).card := by
      have count (b : (X ⊕ Y) →₀ ℕ) :
          Fintype.card {i : MixedCopy b // label i.1 ≠ .impulse} = (regularCopies label b).card := by
        simp [regularCopies,Fintype.card_subtype]
      rw [← count,← count]
      exact Fintype.card_congr eqv.symm
    have order := key.conductor m cards rCard
    have eq := eq_of_ordered_conductors (conductorOfCopy label top.val)
      (conductorOfCopy label m.val ∘ σ) (fun j => monotone j (readNZ j))
      (by simpa only [Function.comp_apply, Equiv.sum_comp σ,conductorSum] using order)
    exact types fun j => by
      by_contra unequal
      exact readNZ j ((atEqual j (eq j)).trans (if_neg unequal))

/-- The nonzero tensor coordinate is a polynomial in the residual
ray variables only. This statement remains over the rational field. -/
theorem fixedRayCoordinateNonzero (m₀ : P.support) :
    let rays (n : (X ⊕ Y) →₀ ℕ) := Finsupp.comapDomain Sum.inr n Sum.inr_injective.injOn
    let multiplicity (m : P.support) :=
      ∑ σ : MixedCopy m₀.val ≃ MixedCopy m.val, if ∀ j, (σ j).1 = j.1 then (1:ℚ) else 0
    ∀ y : Y → ℂ, AlgebraicIndependent ℚ y →
      MvPolynomial.aeval y
        (∑ m : P.support, MvPolynomial.monomial (rays m.val) (P.coeff m.val*multiplicity m)) ≠ 0 := by
  intro rays multiplicity y ai zero
  exact selectedRawTensorNonzero P m₀ (algebraicIndependent_iff.mp ai _ zero)

end ArticleI.Manuscript.WindowRawArrays
