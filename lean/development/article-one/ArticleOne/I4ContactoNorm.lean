import ArticleOne.I4ContactoSupply
import Exact.Norm
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] {H G : ℕ}
variable {L : IntermediateField ℚ K} [FiniteDimensional ℚ L]
theorem integralNorm (x : L) (int : IsIntegral ℤ x) (nz : x ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ (M:ℝ) = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ∧
      ∀ φ : K →+* F, ‖(M:F)‖ = ∏ σ : L →ₐ[ℚ] K, ‖φ (σ x)‖ := by
  obtain ⟨z,e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_norm ℚ int)
  have ne : z ≠ 0 := by
    intro ez
    rw [ez,map_zero] at e
    exact (Algebra.norm_ne_zero_iff.mpr nz) e.symm
  refine ⟨z.natAbs,Int.natAbs_pos.mpr ne,?_,?_⟩
  · rw [← norm_prod,← Algebra.norm_eq_prod_embeddings,← e,← IsScalarTower.algebraMap_apply]
    rw [show algebraMap ℤ ℂ z = (z:ℂ) by simp,Complex.norm_intCast]
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  intro φ
  let : IsAlgClosed K := closedK
  rw [← norm_prod,← map_prod,← Algebra.norm_eq_prod_embeddings,← e,← IsScalarTower.algebraMap_apply]
  rw [show algebraMap ℤ K z = (z:K) by simp,map_intCast]
  rcases le_total 0 z with h|h
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,norm_neg]

lemma finiteFactor (φ : K →+* F) (x : L) (int : IsIntegral ℤ x)
    (bounded : ∀ a : K, IsIntegral ℤ a → ‖φ a‖ ≤ 1) :
    (∏ σ : L →ₐ[ℚ] K, ‖φ (σ x)‖) ≤ ‖φ (x:K)‖ := by
  rw [← mul_prod_erase _ _ (mem_univ L.val)]
  refine le_trans (mul_le_mul_of_nonneg_left (show (∏ σ ∈ univ.erase L.val, ‖φ (σ x)‖) ≤ 1 from ?_) (norm_nonneg _)) (mul_one _).le
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro σ _
  exact bounded _ (int.map σ)
