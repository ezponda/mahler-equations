import ArticleOne.I4DispersaPrinted
import Mathlib.NumberTheory.NumberField.House

noncomputable section
namespace I4Dispersa.Printed
open NumberField MvPolynomial Real Filter
open scoped NumberField Classical

variable {K J : Type} [Field K] [NumberField K]

/-- Logarithm of the maximum of one and all conjugate coefficient norms. -/
def integerHeight (P : MvPolynomial J (𝓞 K)) :=
  height (algebraMap (𝓞 K) K) (fun σ : K →ₐ[ℚ] ℂ => σ.toRingHom) P

def CoeffBound (x : K) (h : ℝ) :=
  ∃ a : 𝓞 K, (a : K) = x ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ a‖ ≤ exp h

theorem integerCoeff (P : MvPolynomial J (𝓞 K)) (i : J →₀ ℕ) :
    CoeffBound ((MvPolynomial.map (algebraMap (𝓞 K) K) P).coeff i) (integerHeight P) :=
  transfer _ (fun σ : K →ₐ[ℚ] ℂ => σ.toRingHom) P i

/-- Transfer a logarithmic measure together with nonvanishing to the exact height. -/
theorem integerMeasure (τ : K →+* ℂ) (ξ : J → ℂ) (C δ : ℝ)
    (nonzero : ∀ F : MvPolynomial J K, F ≠ 0 → eval₂Hom τ ξ F ≠ 0)
    (bound : ∀ u : ℕ, ∀ᶠ h : ℝ in atTop, ∀ F : MvPolynomial J K, F ≠ 0 →
      F.totalDegree ≤ u → (∀ i ∈ F.support, CoeffBound (F.coeff i) h) →
      -(C*h*exp (C*(log h)^(1-δ))) ≤ log ‖eval₂Hom τ ξ F‖)
    (u : ℕ) : ∃ h₀ : ℝ, ∀ P : MvPolynomial J (𝓞 K), P ≠ 0 → P.totalDegree ≤ u →
      let h := integerHeight P
      h₀ ≤ h → exp (-(C*h*exp (C*(log h)^(1-δ)))) ≤
        ‖eval₂Hom (τ.comp (algebraMap (𝓞 K) K)) ξ P‖ := by
  have positiveBound (degree : ℕ) :
      ∀ᶠ h : ℝ in atTop, ∀ F : MvPolynomial J K, F ≠ 0 → F.totalDegree ≤ degree →
        (∀ i ∈ F.support, CoeffBound (F.coeff i) h) →
        exp (-(C*h*exp (C*(log h)^(1-δ)))) ≤ ‖eval₂Hom τ ξ F‖ := by
    filter_upwards [bound degree] with h estimate F nz deg coeff
    exact (le_log_iff_exp_le (norm_pos_iff.mpr (nonzero F nz))).mp (estimate F nz deg coeff)
  simpa only [integerHeight, eval₂Hom_map_hom] using
    (printed (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
      (fun σ : K →ₐ[ℚ] ℂ => σ.toRingHom) (eval₂Hom τ ξ) C δ positiveBound u)

theorem integerNormLower (τ : K →+* ℂ) {a : 𝓞 K} (nz : a ≠ 0) {h : ℝ}
    (b : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ a‖ ≤ exp h) :
    exp (-((Module.finrank ℚ K - 1 : ℕ)*h)) ≤ ‖τ a‖ := by
  have hn : 1 ≤ ‖Algebra.norm ℚ (a : K)‖ := by
    rw [Algebra.norm_localization (Rₘ := ℚ) (Sₘ := K) ℤ (nonZeroDivisors ℤ)]
    have n : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr nz
    change 1 ≤ ‖((Algebra.norm ℤ a : ℤ):ℚ)‖
    rw [← Rat.norm_cast_real, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs n
  have hb : house (a : K) ≤ exp h := by
    rw [house_eq_sup']
    have v : Finset.univ.sup' Finset.univ_nonempty
        (fun σ : K →+* ℂ => ‖σ (a : K)‖₊) ≤ (exp h).toNNReal :=
      Finset.sup'_le _ _ (fun σ _ =>
        (Real.le_toNNReal_iff_coe_le (exp_pos h).le).mpr (b σ.toRatAlgHom))
    exact (NNReal.coe_le_coe.mpr v).trans_eq (Real.coe_toNNReal _ (exp_pos h).le)
  have hb' := pow_le_pow_left₀ (house_nonneg _) hb (Module.finrank ℚ K - 1)
  have hnorm := hn.trans ((norm_norm_le_norm_mul_house_pow (a : K) τ).trans
    (mul_le_mul_of_nonneg_left hb' (norm_nonneg _)))
  rw [← Real.exp_nat_mul] at hnorm
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  simpa [mul_comm] using hnorm

theorem constantMeasure (τ : K →+* ℂ) (ξ : J → ℂ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ P : MvPolynomial J (𝓞 K), P ≠ 0 → P.totalDegree = 0 →
        let h := integerHeight P
        exp (-(C*h*exp (C*(log h)^(1-δ)))) ≤
          ‖eval₂Hom (τ.comp (algebraMap (𝓞 K) K)) ξ P‖ := by
  let C : ℝ := Module.finrank ℚ K + 1
  refine ⟨C,1,by unfold C; positivity,one_pos,?_⟩
  intro P nz degree h
  have e := totalDegree_eq_zero_iff_eq_C.mp degree
  have n : P.coeff 0 ≠ 0 := by
    intro z
    apply nz
    rw [e,z,map_zero]
  have b : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (P.coeff 0 : 𝓞 K)‖ ≤ exp h := by
    obtain ⟨a,ae,ab⟩ := integerCoeff P 0
    rw [coeff_map] at ae
    exact fun σ => by simpa only [ae] using ab σ
  have hp : 0 ≤ h := by
    unfold h integerHeight height
    apply log_nonneg
    exact Finset.le_sup' id (Finset.mem_insert_self _ _)
  have v := integerNormLower τ n b
  conv_rhs => rw [e,eval₂Hom_C,RingHom.comp_apply]
  apply le_trans _ v
  apply exp_le_exp.mpr
  rw [sub_self,rpow_zero,mul_one]
  have q : ((Module.finrank ℚ K - 1 : ℕ):ℝ) ≤ C := by
    unfold C
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have ec : 1 ≤ exp C := one_le_exp_iff.mpr (by unfold C; positivity)
  have ch : 0 ≤ C*h := mul_nonneg (by unfold C; positivity) hp
  linarith [mul_le_mul_of_nonneg_right q hp, mul_le_mul_of_nonneg_left ec ch]

theorem emptyMeasure [IsEmpty J] (τ : K →+* ℂ) (ξ : J → ℂ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ P : MvPolynomial J (𝓞 K), P ≠ 0 →
        let h := integerHeight P
        exp (-(C*h*exp (C*(log h)^(1-δ)))) ≤
          ‖eval₂Hom (τ.comp (algebraMap (𝓞 K) K)) ξ P‖ := by
  obtain ⟨C,δ,cp,dp,estimate⟩ := constantMeasure τ ξ
  refine ⟨C,δ,cp,dp,fun P nz => estimate P nz ?_⟩
  exact totalDegree_eq_zero_iff_eq_C.mpr P.eq_C_of_isEmpty

end I4Dispersa.Printed
