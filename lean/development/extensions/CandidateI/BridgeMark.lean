import ArticleOne.I4DescensoMark

/-!
# Remark after Theorem 2.1 (`main`): the test for (mark), necessity

Article I, `operators.tex`: "No finite place may contract `α`, and each conjugate of `α` of
modulus less than one must be a root of unity times `α` or `ᾱ`. Indeed the first condition says
exactly that `α^{-1}` is integral. Raising to the power `e` in (mark) gives the second condition."
`mark_test_necessary`: (mark) with exponent `e` implies that `α^{-1}` is integral and that every
conjugate `σ(α)` (`σ : ℚ(α) → ℂ`) with `|σ(α)| < 1` is `ζ ι(α)` or `ζ conj(ι(α))` with `ζ^e = 1`.
Not covered: the converse (common multiple of the orders and extension of embeddings from
`ℚ(β_e)` to `ℚ(α)`).
-/

set_option autoImplicit false
open NumberField IntermediateField
open scoped ComplexConjugate

namespace CandidateI.BridgeMark

variable {K : Type*} [Field K] [NumberField K]

/-- **The test for (mark), necessity.** -/
theorem mark_test_necessary {ι : K →+* ℂ} {α : K} {e : ℕ} (h : I4Descenso.Mark.Condition ι α e) :
    IsIntegral ℤ α⁻¹ ∧
      ∀ σ : ℚ⟮α⟯ →ₐ[ℚ] ℂ, ‖σ ⟨α, mem_adjoin_simple_self ℚ α⟩‖ < 1 →
        ∃ ζ : ℂ, ζ ^ e = 1 ∧ (σ ⟨α, mem_adjoin_simple_self ℚ α⟩ = ζ * ι α ∨
          σ ⟨α, mem_adjoin_simple_self ℚ α⟩ = ζ * conj (ι α)) := by
  have he := h.exponent_pos
  have hια : ι α ≠ 0 := norm_pos_iff.mp h.inside.1
  have hα : α ≠ 0 := fun h0 => hια (by rw [h0, map_zero])
  refine ⟨IsIntegral.of_pow he h.integral, ?_⟩
  intro σ hσ
  set a : ℚ⟮α⟯ := ⟨α, mem_adjoin_simple_self ℚ α⟩ with ha
  have ha0 : a ≠ 0 := fun h0 => hα (congrArg Subtype.val h0)
  have hσa : σ a ≠ 0 := (map_ne_zero σ).mpr ha0
  have hβ : (α⁻¹) ^ e ∈ ℚ⟮α⟯ := pow_mem (inv_mem (mem_adjoin_simple_self ℚ α)) e
  have hle : ℚ⟮(α⁻¹) ^ e⟯ ≤ ℚ⟮α⟯ := adjoin_simple_le_iff.mpr hβ
  let τ : ℚ⟮(α⁻¹) ^ e⟯ →ₐ[ℚ] ℂ := σ.comp (IntermediateField.inclusion hle)
  have hincl : IntermediateField.inclusion hle (I4Descenso.Mark.reciprocal α e) = (a⁻¹) ^ e := by
    apply Subtype.ext
    simp [I4Descenso.Mark.reciprocal, a]
  have hτ : τ (I4Descenso.Mark.reciprocal α e) = ((σ a)⁻¹) ^ e := by
    simp only [τ, AlgHom.comp_apply, hincl, map_pow, map_inv₀]
  have hgt : 1 < ‖τ (I4Descenso.Mark.reciprocal α e)‖ := by
    rw [hτ, norm_pow, norm_inv]
    have h0 : 0 < ‖σ a‖ := norm_pos_iff.mpr hσa
    exact one_lt_pow₀ (one_lt_inv₀ h0 |>.mpr hσ) he.ne'
  by_cases h1 : τ (I4Descenso.Mark.reciprocal α e) = ι ((α⁻¹) ^ e)
  · refine ⟨σ a / ι α, ?_, Or.inl ?_⟩
    · rw [hτ, map_pow, map_inv₀] at h1
      have h2 : (σ a) ^ e = (ι α) ^ e := by
        have := congrArg (fun x => x⁻¹) h1
        simpa only [inv_pow, inv_inv] using this
      rw [div_pow, h2, div_self (pow_ne_zero _ hια)]
    · field_simp
  by_cases h2 : τ (I4Descenso.Mark.reciprocal α e) = conj (ι ((α⁻¹) ^ e))
  · have hc : conj (ι α) ≠ 0 := (map_ne_zero _).mpr hια
    refine ⟨σ a / conj (ι α), ?_, Or.inr ?_⟩
    · rw [hτ, map_pow, map_inv₀, map_pow, map_inv₀] at h2
      have h3 : (σ a) ^ e = (conj (ι α)) ^ e := by
        have := congrArg (fun x => x⁻¹) h2
        simpa only [inv_pow, inv_inv] using this
      rw [div_pow, h3, div_self (pow_ne_zero _ hc)]
    · field_simp
  exact absurd (h.conjugates τ h1 h2) (not_le.mpr hgt)

end CandidateI.BridgeMark
