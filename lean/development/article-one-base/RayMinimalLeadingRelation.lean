import RayMinimalLeadingEigen
import Mathlib.Order.WellFounded

/-! Choose and normalize a least leading monomial in a nonzero
functional relation ideal. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped MonomialOrder

set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem rayMinimalLeadingRelation {F E S : Type} [Field F] [CommRing E]
    (ι : F →+* E) (f : S → E) (m : MonomialOrder S)
    (h : ∃ P : MvPolynomial S F, P ≠ 0 ∧ eval₂Hom ι f P = 0) :
    ∃ P : MvPolynomial S F, P ≠ 0 ∧ eval₂Hom ι f P = 0 ∧ m.leadingCoeff P = 1 ∧
      ∀ Q : MvPolynomial S F, Q ≠ 0 → eval₂Hom ι f Q = 0 → m.degree P ≼[m] m.degree Q := by
  classical
  let rel := eval₂Hom ι f
  let good := {d : m.syn | ∃ P : MvPolynomial S F, P ≠ 0 ∧ rel P = 0 ∧ m.toSyn (m.degree P) = d}
  have nonempty : good.Nonempty := by
    obtain ⟨P,pn,root⟩ := h
    exact ⟨_,P,pn,root,rfl⟩
  obtain ⟨d,hd,minimal⟩ := wellFounded_lt.has_min good nonempty
  obtain ⟨P,pn,root,degree⟩ := hd
  let c := m.leadingCoeff P
  have cn : c ≠ 0 := (m.leadingCoeff_eq_zero_iff).not.mpr pn
  let A := C c⁻¹ * P
  have const : C c⁻¹ ≠ (0 : MvPolynomial S F) := by simp [cn]
  have same : m.degree A = m.degree P := by
    rw [m.degree_mul const pn, m.degree_C, zero_add]
  have normalized : m.leadingCoeff A = 1 := by
    rw [m.leadingCoeff_mul, m.leadingCoeff_C]
    exact inv_mul_cancel₀ cn
  refine ⟨A, mul_ne_zero const pn, ?_, normalized, ?_⟩
  · change rel (C c⁻¹ * P) = 0
    rw [map_mul, root, mul_zero]
  · intro Q qn qroot
    rw [same, degree]
    exact le_of_not_gt (minimal _ ⟨Q,qn,qroot,rfl⟩)

end ArticleI.Manuscript
