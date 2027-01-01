import ArticleOne.I4BaseGrade
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real
open scoped Classical NumberField
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {L T : ℝ} {x : K}

theorem lower (τ : K →+* ℂ) (h : IntegralHouse ((D:K)*x) L)
    (dp : 0 < D) (dl : (D:ℝ) ≤ exp T) (nz : τ x ≠ 0) :
    exp (-(((nEmb K:ℝ)-1)*L+T)) ≤ ‖τ x‖ := by
  let t : K →ₐ[ℚ] ℂ := τ.toRatAlgHom
  obtain ⟨y,e,b⟩ := h
  have v : ‖t y‖ = D*‖τ x‖ := by
    change ‖τ (y:K)‖ = _
    rw [e,map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  have yp : 0 < ‖t y‖ := by rw [v]; exact mul_pos (Nat.cast_pos.mpr dp) (norm_pos_iff.mpr nz)
  have yn : y ≠ 0 := by intro z; simp [z] at yp
  have np : (1:ℝ) ≤ (Algebra.norm ℤ y).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr yn)
  rw [normProd,← mul_prod_erase _ _ (mem_univ t),v] at np
  have bound : (∏ σ ∈ univ.erase t, ‖σ (y:K)‖) ≤ exp (((nEmb K:ℝ)-1)*L) := by
    apply (prod_le_prod₀ (s := univ.erase t) (fun σ _ => norm_nonneg (σ (y:K)))
      (fun σ _ => b σ)).trans
    rw [prod_const,← Real.exp_nat_mul,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨t⟩),Nat.cast_one]
    exact le_rfl
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (by positivity),exp_add]
  apply le_trans np
  rw [show ‖τ x‖ * (exp (((nEmb K:ℝ)-1)*L) * exp T) =
      exp T * ‖τ x‖ * exp (((nEmb K:ℝ)-1)*L) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right dl (norm_nonneg _)) bound
    (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

theorem upper (τ : K →+* ℂ) (h : IntegralHouse ((D:K)*x) L) (dp : 0 < D) :
    ‖τ x‖ ≤ exp L := by
  obtain ⟨y,e,b⟩ := h
  have v : ‖τ (y:K)‖ ≤ exp L := b τ.toRatAlgHom
  rw [e,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at v
  exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast dp : (1:ℝ) ≤ D)).trans v
end I4Base.First
