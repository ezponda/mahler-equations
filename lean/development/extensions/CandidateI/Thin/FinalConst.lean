import CandidateI.Thin.FinalHeight
import ArticleOne.I4ContactoFiniteTransport

/-!
# Theorem `thin` of Article I: the constant case (product formula)

Article I, `papers/I/thin.tex`, "Proof of Theorem `thin`(a) and (b)": "If `R₀` is a nonzero
constant, in particular if the rank is zero, the product formula gives
`log |R₀|_v ≥ -e ℓ(R₀)`". Here for a nonzero algebraic integer `x` of a number field
`E ⊂ K` and any embedding `φ` of `K` at a place `v` of a number field `E₁`
(`constant_bound`): `|φ(x)| ≥ exp(-C log B)` for every bound `B ≥ 1` of the house of `x`. The
product formula is used through the norm: `N(x)` is a nonzero rational integer, and at a finite
place the other conjugates are integral.
-/

set_option autoImplicit false
open ArticleI NumberField Real Finset I4Contacto
open scoped Classical

namespace CandidateI.Thin.Final
noncomputable section

variable (E : IntermediateField ℚ K) [NumberField E]

theorem norm_le_pow {M : ℕ} {x : E} (eq : (M : ℝ) = ∏ σ : E →ₐ[ℚ] ℂ, ‖σ x‖) {B : ℝ}
    (hB : 1 ≤ B) (h : house x ≤ B) : (M : ℝ) ≤ B ^ Module.finrank ℚ E := by
  rw [eq]
  have s : ∏ σ : E →ₐ[ℚ] ℂ, ‖σ x‖ ≤ ∏ _σ : E →ₐ[ℚ] ℂ, B :=
    prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ =>
      (norm_embedding_le_house x (σ : E →+* ℂ)).trans h
  refine s.trans ?_
  rw [prod_const, card_univ]
  exact pow_le_pow_right₀ hB (Nat.card_eq_fintype_card.symm.trans_le (card_algHom_le_finrank ℚ E ℂ))

/-- **The constant case**, at every place. -/
theorem constant_bound {E₁ : Type} [Field E₁] [NumberField E₁] (v : I4Descenso.Place E₁)
    (φ : K →+* I4Descenso.evaluationField v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : 𝓞 E, x ≠ 0 → ∀ B : ℝ, 1 ≤ B → house (x : E) ≤ B →
      exp (-(C * Real.log B)) ≤ ‖φ ((x : E) : K)‖ := by
  let n := Module.finrank ℚ E
  cases v with
  | inl w =>
    change K →+* ℂ at φ
    refine ⟨n, Nat.cast_nonneg _, fun x hx B hB h => ?_⟩
    change _ ≤ ‖φ ((x : E) : K)‖
    have hx' : (x : E) ≠ 0 := fun z => hx (RingOfIntegers.ext (by simpa using z))
    obtain ⟨M, pM, -, mul⟩ := integralNorm (F := ℂ) (x : E) x.isIntegral_coe hx'
    have e := mul φ
    have one : (1 : ℝ) ≤ ‖(M : ℂ)‖ := by
      rw [Complex.norm_natCast]
      exact_mod_cast pM
    rw [e, ← mul_prod_erase _ _ (mem_univ E.val)] at one
    have rest : ∏ σ ∈ univ.erase E.val, ‖φ (σ (x : E))‖ ≤ B ^ n := by
      have s : ∏ σ ∈ univ.erase E.val, ‖φ (σ (x : E))‖ ≤ ∏ _σ ∈ univ.erase E.val, B :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ =>
          (norm_embedding_le_house (x : E) (φ.comp (σ : E →+* K))).trans h
      refine s.trans ?_
      rw [prod_const]
      refine pow_le_pow_right₀ hB (((card_le_card (erase_subset _ _)).trans_eq card_univ).trans ?_)
      exact Nat.card_eq_fintype_card.symm.trans_le (card_algHom_le_finrank ℚ E K)
    have pos : 0 < B ^ n := pow_pos (by linarith) _
    have eq : exp (-((n : ℝ) * Real.log B)) = (B ^ n)⁻¹ := by
      rw [exp_neg, ← Real.log_pow, exp_log pos]
    rw [eq, inv_le_iff_one_le_mul₀ pos]
    exact one.trans (mul_le_mul_of_nonneg_left rest (norm_nonneg _))
  | inr w =>
    let D := Module.finrank ℚ E₁
    refine ⟨D * n, by positivity, fun x hx B hB h => ?_⟩
    have hx' : (x : E) ≠ 0 := fun z => hx (RingOfIntegers.ext (by simpa using z))
    obtain ⟨M, pM, prod, mul⟩ :=
      integralNorm (F := I4Descenso.evaluationField (.inr w)) (x : E) x.isIntegral_coe hx'
    have a1 := finiteFactor φ (x : E) x.isIntegral_coe
      fun a ha => norm_le_one_of_integral φ (finiteEvaluationUltra w) a ha
    rw [← mul φ, evaluationNormNat] at a1
    have a2 := (finitePlaceNatBounds w M).2 pM
    have a3 := norm_le_pow E prod hB h
    have pM' : (0 : ℝ) < M := by exact_mod_cast pM
    have pos : 0 < (B ^ n) ^ D := pow_pos (pow_pos (by linarith) _) _
    have eq : exp (-((D : ℝ) * n * Real.log B)) = ((B ^ n) ^ D)⁻¹ := by
      rw [exp_neg, mul_assoc, ← Real.log_pow, ← Real.log_pow, exp_log pos]
    rw [eq]
    exact ((inv_le_inv₀ pos (pow_pos pM' _)).mpr (pow_le_pow_left₀ pM'.le a3 _)).trans
      (a2.trans a1)

end
end CandidateI.Thin.Final
