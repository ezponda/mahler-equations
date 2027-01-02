import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseMarkedA2
import ArticleOne.I4DescensoIndependentRoutes
import Mathlib.FieldTheory.Minpoly.IsConjRoot

namespace I6bA2
open ArticleI I4Descenso IntermediateField
open scoped ComplexConjugate
noncomputable section

/-- The power α⁻ᵉ in the given complex inclusion. -/
def reciprocalPower (a : K) (e : ℕ) : ℂ := ((embed a)⁻¹)^e

/-- The conjugate condition of R6b, expressed using minimal-polynomial
conjugates in ℂ. The disc condition is supplied separately. -/
def PowerCondition (a : K) (e : ℕ) : Prop :=
  0 < e ∧ IsIntegral ℤ (reciprocalPower a e) ∧
    ∀ z : ℂ, IsConjRoot ℚ (reciprocalPower a e) z →
      z ≠ reciprocalPower a e → z ≠ conj (reciprocalPower a e) → ‖z‖ ≤ 1

private def inclusion (a : K) : pointField a →ₐ[ℚ] ℂ :=
  embed.toRatAlgHom.comp (IntermediateField.val (pointField a))

private theorem inclusion_power (a : K) (e : ℕ) :
    inclusion a ((pointGenerator a)⁻¹ ^ e) = reciprocalPower a e := by
  simp only [map_pow, map_inv₀]
  rfl

theorem markedPoint_of_powerCondition {a : K} {e : ℕ} (ha : InDisc a)
    (h : PowerCondition a e) : MarkedPoint a e := by
  let x := (pointGenerator a)⁻¹ ^ e
  have read : inclusion a x = reciprocalPower a e := inclusion_power a e
  have inside : 0 < ‖embed a‖ ∧ ‖embed a‖ < 1 :=
    ⟨norm_pos_iff.mpr ((map_ne_zero embed).mpr ha.1),ha.2⟩
  apply Mark.Condition.ofInclusion (ι := embed.comp (pointInclusion a))
    (α := pointGenerator a) inside h.1
  · exact read.symm ▸ h.2.1
  · intro σ h₁ h₂
    let j := (inclusion a).comp (IntermediateField.val ℚ⟮x⟯)
    let z := Mark.reciprocal (pointGenerator a) e
    have zj : j z = reciprocalPower a e := read
    have hc : IsConjRoot ℚ (reciprocalPower a e) (σ z) := by
      change minpoly ℚ (reciprocalPower a e) = minpoly ℚ (σ z)
      rw [← zj,minpoly.algHom_eq j j.injective,minpoly.algHom_eq σ σ.injective]
    exact h.2.2 (σ z) hc (read ▸ h₁) (read ▸ h₂)

theorem powerCondition_of_markedPoint {a : K} {e : ℕ} (h : MarkedPoint a e) :
    PowerCondition a e := by
  let x := (pointGenerator a)⁻¹ ^ e
  have read : inclusion a x = reciprocalPower a e := inclusion_power a e
  have integral : IsIntegral ℤ (reciprocalPower a e) :=
    read ▸ (Mark.integralAtInclusion (inclusion a).toRingHom x).mpr h.integral
  refine ⟨h.exponent_pos,integral,?_⟩
  intro z hz h₁ h₂
  have minEq : minpoly ℚ (reciprocalPower a e) = minpoly ℚ x := by
    rw [← read,minpoly.algHom_eq (inclusion a) (inclusion a).injective]
  have zmem : z ∈ (minpoly ℚ x).aroots ℂ := by
    rw [← minEq]
    exact (isConjRoot_iff_mem_minpoly_aroots (integral.tower_top (A := ℚ))).mp hz
  let hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let σ : ℚ⟮x⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hx).symm ⟨z,zmem⟩
  have σz : σ (Mark.reciprocal (pointGenerator a) e) = z :=
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx ⟨z,zmem⟩
  have bound := h.conjugates σ (by rw [σz]; exact read.symm ▸ h₁)
    (by rw [σz]; exact read.symm ▸ h₂)
  simpa only [σz] using bound

theorem markedPoint_iff {a : K} {e : ℕ} (ha : InDisc a) :
    MarkedPoint a e ↔ PowerCondition a e :=
  ⟨powerCondition_of_markedPoint, markedPoint_of_powerCondition ha⟩

/-- Full A(2) at the marked point, for the printed scalar equations with
one alphabet per row. The conclusion includes the affine ideal. -/
theorem varyingMarked [ExternalInput.Evertse] {I : Type} [Fintype I] (f : I → Series) {a : K} {e : ℕ}
    (mark : MarkedPoint a e) (sol : ∀ i, ∃ S, SolutionOn S (f i)) :
    I4Base.Conclusion f a :=
  ⟨I4Base.PrintedMark.specializes (pointInclusion a) (pointGenerator a) e mark sol,
    IndependentRoutes.functionalDegree f sol⟩

theorem atPowerCondition [ExternalInput.Evertse] {I : Type} [Fintype I] (f : I → Series) {a : K} {e : ℕ}
    (ha : InDisc a) (h : PowerCondition a e) (sol : ∀ i, ∃ S, SolutionOn S (f i)) :
    I4Base.Conclusion f a :=
  varyingMarked f (markedPoint_of_powerCondition ha h) sol

def A2 : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → Series) (a : K), InDisc a →
    (∃ e : ℕ, PowerCondition a e) → (∀ i, ∃ S, SolutionOn S (f i)) →
    I4Base.Conclusion f a

theorem second [ExternalInput.Evertse] : A2 := by
  intro I _ f a ha mark sol
  obtain ⟨e,he⟩ := mark
  exact atPowerCondition f ha he sol

end
end I6bA2
