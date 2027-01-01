import ArticleOne.I4ContactoFieldTransfer
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {L : IntermediateField ℚ K} [FiniteDimensional ℚ L]
theorem ratioBudget (x : L) (hx : IsIntegral ℤ x) (nz : x ≠ 0) {B : ℝ} (bp : 1 ≤ B)
    (bound : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B) :
    ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ B^(Module.finrank ℚ L) ∧ IsIntegral ℤ ((Q:L)/x) ∧
      ∀ σ : L →ₐ[ℚ] ℂ, ‖σ ((Q:L)/x)‖ ≤ B^(Module.finrank ℚ L) := by
  obtain ⟨z,e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_norm ℚ hx)
  have ne : z ≠ 0 := by
    intro ez
    rw [ez,map_zero] at e
    exact (Algebra.norm_ne_zero_iff.mpr nz) e.symm
  have prod : (z:ℂ) = ∏ σ : L →ₐ[ℚ] ℂ, σ x := by
    rw [← Algebra.norm_eq_prod_embeddings,← e,← IsScalarTower.algebraMap_apply]
    simp
  have co (σ : L →ₐ[ℚ] ℂ) : σ ((z:L)/x) = ∏ t ∈ univ.erase σ, t x := by
    rw [map_div₀,map_intCast,prod,← mul_prod_erase _ _ (mem_univ σ),mul_div_cancel_left₀ _
      (show σ x ≠ 0 from (map_ne_zero_iff _ σ.injective).mpr nz)]
  have it : IsIntegral ℤ ((z:L)/x) := by
    let σ := original L
    apply (isIntegral_algHom_iff (σ.restrictScalars ℤ) σ.injective).mp
    change IsIntegral ℤ (σ _)
    rw [co]
    exact IsIntegral.prod _ fun t _ => hx.map t
  have le (s : Finset (L →ₐ[ℚ] ℂ)) : ‖∏ σ ∈ s, σ x‖ ≤ B^(Module.finrank ℚ L) := by
    rw [norm_prod]
    have h := Finset.prod_le_prod₀ (s:=s) (fun i _ => norm_nonneg (i x)) (fun i _ => bound i)
    rw [prod_const] at h
    exact h.trans (pow_le_pow_right₀ bp (by simpa using card_le_univ s))
  refine ⟨z.natAbs,Int.natAbs_pos.mpr ne,?_,?_,?_⟩
  · have l := le univ
    rw [← prod,Complex.norm_intCast] at l
    rwa [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  · rw [← Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 z with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h,Int.cast_neg,neg_div]
    exact it.neg
  intro σ
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h,co]; exact le _
  rw [abs_of_nonpos h,Int.cast_neg,neg_div,map_neg,norm_neg,co]
  exact le _
