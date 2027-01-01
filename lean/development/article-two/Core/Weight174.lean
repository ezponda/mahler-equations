import Core.Orbit174
noncomputable section
namespace II174.Orbit
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Classical
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]

variable {x y : Ω} {z : C} {Q : ℕ}
theorem coeffTwist (P : C[X]) (z : C) (i : ℕ) :
    (P.comp (Polynomial.C z*X)).coeff i = P.coeff i*z^i := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => rw [add_comp,coeff_add,ha,hb,coeff_add,add_mul]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,
      ← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

theorem single (hx : Transcendental C x) (hz : IsPrimitiveRoot z Q)
    (P : C[X]) (deg : P.natDegree < Q) (w : ℕ)
    (e : aeval (algebraMap C Ω z*x) P = aeval x P * (algebraMap C Ω z)^w) :
    ∃ c : C, aeval x P = algebraMap C Ω c*x^P.natDegree ∧
      (aeval x P ≠ 0 → z^P.natDegree = z^w) := by
  have E : P.comp (Polynomial.C z*X) = P * Polynomial.C (z^w) := by
    apply transcendental_iff_injective.mp hx
    rw [aeval_comp,map_mul,aeval_C,aeval_X,map_mul,aeval_C,map_pow,e]
  have h (i) (hi : P.coeff i ≠ 0) : z^i = z^w := by
    have H := congrArg (fun F : C[X] => F.coeff i) E
    simp only [coeffTwist,coeff_mul_C] at H
    exact mul_left_cancel₀ hi H
  by_cases hn : P = 0
  · subst P;exact ⟨0,by simp⟩
  have H := h _ (show P.coeff P.natDegree ≠ 0 by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn)
  refine ⟨P.leadingCoeff,?_,fun _ => H⟩
  have F : P = Polynomial.C P.leadingCoeff*X^P.natDegree := by
    ext i
    rw [coeff_C_mul_X_pow]
    split
    · next e => subst i;exact coeff_natDegree
    · next e =>
      by_contra n
      have := hz.pow_inj ((le_natDegree_of_ne_zero n).trans_lt deg) deg ((h i n).trans H.symm)
      exact e (by omega)
  conv_lhs => rw [F,map_mul,aeval_C,map_pow,aeval_X]

theorem miniMove (F : IntermediateField C Ω) [Algebra.IsIntegral F Ω]
    (τ : Ω ≃ₐ[C] Ω) (h : F.map τ.toAlgHom = F) :
    (mini F y).map τ.toRingEquiv.toRingHom = mini F (τ y) := by
  let e := F.equivMap τ.toAlgHom
  have E : (mini F y).map τ.toRingEquiv.toRingHom = mini (F.map τ.toAlgHom) (τ y) := by
    unfold mini
    have eq : _ = minpoly (F.map τ.toAlgHom) (τ y) := minpoly.map_eq_of_equiv_equiv (f:=e.toRingEquiv) (g:=τ.toRingEquiv) (by rfl) y
    rw [← eq,
      Polynomial.map_map,Polynomial.map_map]
    rfl
  rwa [h] at E

theorem fixesField (τ : Ω ≃ₐ[C] Ω) (zn : z ≠ 0) (e : τ x = algebraMap C Ω z*x) :
    C⟮x⟯.map τ.toAlgHom = C⟮x⟯ := by
  rw [adjoin_map,Set.image_singleton,show τ.toAlgHom x = _ from e]
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self C x))
  · apply adjoin_simple_le_iff.mpr
    have H := mem_adjoin_simple_self C (algebraMap C Ω z*x)
    have D := div_mem H (IntermediateField.algebraMap_mem C⟮algebraMap C Ω z*x⟯ z)
    rwa [mul_div_cancel_left₀ _ ((_root_.map_ne_zero (algebraMap C Ω)).mpr zn)] at D

theorem scalar [IsAlgClosed C] (h : IsAlgebraic C y) : y ∈ Set.range (algebraMap C Ω) := by
  obtain ⟨P,n,e⟩ := h
  exact (IsAlgClosed.splits P).mem_range_of_isRoot n (by rw [IsRoot,eval_map];exact e)

theorem scalarPow [IsAlgClosed C] {n : ℕ} (hn : 0 < n) (h : y^n ∈ Set.range (algebraMap C Ω)) :
    y ∈ Set.range (algebraMap C Ω) := by
  obtain ⟨c,e⟩ := h
  apply scalar
  apply IsAlgebraic.of_pow hn
  rw [← e]
  exact (isIntegral_algebraMap).isAlgebraic
