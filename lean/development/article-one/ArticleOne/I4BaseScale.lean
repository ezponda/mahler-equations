import ArticleOne.I4BaseRank
noncomputable section
namespace I4Base
open MvPolynomial
variable {F E I : Type} [Field F] [Field E] [Algebra F E]

theorem scaleIndependent {y z : I → E} (c : I → F) (nz : ∀ i, c i ≠ 0)
    (e : ∀ i, z i = algebraMap F E (c i) * y i)
    (ai : AlgebraicIndependent F y) : AlgebraicIndependent F z := by
  let A (i : I) := C (c i) * (X i : MvPolynomial I F)
  let B (i : I) := C (c i)⁻¹ * (X i : MvPolynomial I F)
  have inv : (aeval B).comp (aeval A) = AlgHom.id F (MvPolynomial I F) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,AlgHom.id_apply]
    unfold A
    rw [map_mul,aeval_C,algebraMap_eq,aeval_X]
    unfold B
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (nz i),map_one,one_mul]
  have eq : (aeval y : MvPolynomial I F →ₐ[F] E).comp (aeval A) = aeval z := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,e]
    exact by simp [A]
  apply algebraicIndependent_iff.mpr
  intro P hp
  rw [← eq,AlgHom.comp_apply] at hp
  have t := DFunLike.congr_fun inv P
  rw [AlgHom.comp_apply,algebraicIndependent_iff.mp ai _ hp,map_zero,AlgHom.id_apply] at t
  exact t.symm

theorem scaleField {y z : I → E} (c : I → F) (nz : ∀ i, c i ≠ 0)
    (e : ∀ i, z i = algebraMap F E (c i) * y i) :
    IntermediateField.adjoin F (Set.range z) = IntermediateField.adjoin F (Set.range y) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rw [e]
    exact mul_mem ((IntermediateField.adjoin F (Set.range y)).algebraMap_mem _)
      (IntermediateField.subset_adjoin F _ ⟨i,rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have h : y i = (algebraMap F E (c i))⁻¹ * z i := by
      rw [e,inv_mul_cancel_left₀ ((map_ne_zero_iff _ (algebraMap F E).injective).mpr (nz i))]
    rw [h]
    exact mul_mem (inv_mem ((IntermediateField.adjoin F (Set.range z)).algebraMap_mem _))
      (IntermediateField.subset_adjoin F _ ⟨i,rfl⟩)
end I4Base
