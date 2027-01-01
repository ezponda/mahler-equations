import Exact.House
import Exact.Gap

/-! A lower bound at the specified embedding. No change of place is made. -/
noncomputable section
namespace ArticleI
open scoped Classical
open Finset
variable {L : IntermediateField ℚ K} [FiniteDimensional ℚ L]

def original (L : IntermediateField ℚ K) : L →ₐ[ℚ] ℂ where
  toRingHom := embed.comp L.val.toRingHom
  commutes' := by intro q; simp

theorem normFloor {x : L} (h : IsIntegral ℤ x) (nz : x ≠ 0) :
    1 ≤ ∏ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ := by
  obtain ⟨z,e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_norm ℚ h)
  have ne : z ≠ 0 := by
    intro ez
    rw [ez,map_zero] at e
    exact (Algebra.norm_ne_zero_iff.mpr nz) e.symm
  rw [← norm_prod,← Algebra.norm_eq_prod_embeddings,← e,← IsScalarTower.algebraMap_apply]
  rw [show algebraMap ℤ ℂ z = (z:ℂ) by simp,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs ne

theorem controlledLower {D n : ℕ} {B : ℝ} {y : L} (hd : 0 < D) (hb : 2 ≤ B)
    (h : controlled D B n y) (nz : y ≠ 0) :
    1 ≤ ‖original L y‖ * ((D:ℝ) * ((D:ℝ)*B)^(univ.erase (original L)).card)^n := by
  have pos : 0 ≤ B := by linarith
  let x := (D:L)^n*y
  have xne : x ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')) nz
  have floor := normFloor h.1 xne
  have scale (σ : L →ₐ[ℚ] ℂ) : ‖σ x‖ = ‖σ y‖ * (D:ℝ)^n := by
    simp [x,norm_pow,mul_comm]
  change 1 ≤ ∏ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ at floor
  rw [← mul_prod_erase _ _ (mem_univ (original L)),scale] at floor
  rw [mul_pow,← pow_mul,mul_comm _ n,pow_mul]
  apply conjugateBound _ (fun σ => σ x) (by positivity) _ floor
  intro σ _
  rw [scale,mul_pow,mul_comm (‖σ y‖)]
  exact mul_le_mul_of_nonneg_left (h.2 σ) (by positivity)

theorem weightEstimates (s : Constants) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ n x, Weight s n x →
      ‖embed x‖ ≤ B^n ∧ (x ≠ 0 → 1 ≤ ‖embed x‖ * B^n) := by
  obtain ⟨L,fin,D,B,hd,hb,ctrl⟩ := commonField s
  let C := (D:ℝ) * ((D:ℝ)*B)^(univ.erase (original L)).card
  have pos : 0 ≤ B := by linarith
  refine ⟨max B C,hb.trans (le_max_left _ _),?_⟩
  intro n x h
  obtain ⟨y,rfl,good⟩ := ctrl n x h
  refine ⟨(good.2 (original L)).trans (pow_le_pow_left₀ pos (le_max_left _ _) _),?_⟩
  intro nz
  have ne : y ≠ 0 := fun e => nz (by rw [e];rfl)
  exact (controlledLower hd hb good ne).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ C by unfold C; positivity)
      (le_max_right B C) _) (norm_nonneg _))
end ArticleI
