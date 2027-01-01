import Common.Degree

/-! A finite set of generators from any basis of the left kernel. -/
noncomputable section
namespace AffineElimination
open MvPolynomial
open scoped Matrix
variable {K E L : Type*} [Field K] [Field E] [Field L]
variable {I J H : Type*} [Fintype I] [Fintype J] [Fintype H]

theorem nullity (M : Matrix I J K) :
    Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = Fintype.card I - M.rank := by
  have hn := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  change Mᵀ.rank + _ = _ at hn
  rw [Matrix.rank_transpose, Module.finrank_pi] at hn
  exact Nat.eq_sub_of_add_eq' hn

variable [Algebra K E]

omit [Fintype J] in
theorem ideal_basis (M : Matrix I J K) (b : I → E)
    (B : Module.Basis H K (LinearMap.ker Mᵀ.mulVecLin)) :
    affineIdeal M b = Ideal.span (Set.range fun i => relation b (B i).val) := by
  let A := Ideal.span (Set.range fun i => relation b (B i).val)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨c, hc, rfl⟩
    let x : LinearMap.ker Mᵀ.mulVecLin := ⟨c, hc⟩
    have h : (∑ i, (B.repr x) i • (B i).val) = c := by
      have hh := congrArg (LinearMap.ker Mᵀ.mulVecLin).subtype (B.sum_repr x)
      rw [map_sum] at hh
      simp only [map_smul] at hh
      exact hh
    change relation b c ∈ A
    rw [← h, relation, map_sum]
    apply A.sum_mem
    intro i _
    rw [map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left A _ (Ideal.subset_span (Set.mem_range_self i))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨(B i).val, (B i).property, rfl⟩

variable [Algebra E L] [Algebra K L] [IsScalarTower K E L]

/-- Exactly as many generators as the number of rows minus the rank suffice. -/
theorem finite_generators (M : Matrix I J K) (b : I → E) {ξ : J → L}
    (hξ : AlgebraicIndependent E ξ) :
    ∃ c : Fin (Fintype.card I - M.rank) → I → K,
      (∀ i, Mᵀ *ᵥ c i = 0) ∧
      RingHom.ker (aeval (R := E) (observe M b ξ)) =
        Ideal.span (Set.range fun i => relation b (c i)) := by
  rw [← nullity M, kernel_eq M b hξ]
  let B := Module.finBasis K (LinearMap.ker Mᵀ.mulVecLin)
  exact ⟨fun i => (B i).val, fun i => (B i).property, ideal_basis M b B⟩

end AffineElimination
