import RayCertifiedCocycles

/-! Enlargement of the arithmetic field by the fixed gauge and
relation coefficients. The integral clearings and all conjugate
bounds extend without changing any constant. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem rayNumberField_include {J : Type} [Finite J] (F : IntermediateField ℚ K)
    (finite : FiniteDimensional ℚ F) (u : J → K) :
    ∃ (L : IntermediateField ℚ K), FiniteDimensional ℚ L ∧ F ≤ L ∧ ∀ j, u j ∈ L := by
  let G := IntermediateField.adjoin ℚ (Set.range u)
  have : Finite (Set.range u) := Set.finite_range u |>.to_subtype
  have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  have finG : FiniteDimensional ℚ G :=
    IntermediateField.finiteDimensional_adjoin fun a _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral
  refine ⟨F ⊔ G, inferInstance, le_sup_left, ?_⟩
  intro j
  exact (show G ≤ F ⊔ G from le_sup_right) (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self j))

theorem rayArithmeticHeight_extend {J : Type} {F L : IntermediateField ℚ K} (le : F ≤ L)
    (N : Matrix J J F) (D : F) {A B : ℝ} (nz : D ≠ 0) (intD : IsIntegral ℤ D)
    (clear : ∀ i j, IsIntegral ℤ (D * N i j))
    (bounds : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ D‖ ≤ A ∧ ∀ i j, ‖σ (D * N i j)‖ ≤ B) :
    let ι := IntermediateField.inclusion le
    ι D ≠ 0 ∧ IsIntegral ℤ (ι D) ∧
      (∀ i j, IsIntegral ℤ (ι D * (N.map ι) i j)) ∧
      (∀ σ : L →ₐ[ℚ] ℂ, ‖σ (ι D)‖ ≤ A ∧ ∀ i j, ‖σ (ι D * (N.map ι) i j)‖ ≤ B) ∧
      (N.map ι).map (embed.comp L.subtype) = N.map (embed.comp F.subtype) := by
  let ι := IntermediateField.inclusion le
  refine ⟨(map_ne_zero ι).mpr nz, intD.map ι, ?_, ?_, ?_⟩
  · intro i j
    change IsIntegral ℤ (ι D * ι (N i j))
    rw [← map_mul]
    exact (clear i j).map ι
  · intro σ
    refine ⟨(bounds (σ.comp ι)).1, fun i j => ?_⟩
    change ‖σ (ι D * ι (N i j))‖ ≤ B
    rw [← map_mul]
    exact (bounds (σ.comp ι)).2 i j
  · rfl

end ArticleI.Manuscript
