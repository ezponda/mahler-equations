import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.House

/-!
# A nonzero algebraic integer is not small at any place (product formula)

Printed (thin.tex, proof of Lemma `thintransfer`, "Lower bound for β"): "since `β_*` is a nonzero
algebraic integer and `n_v ≥ 1/e`, `log|β_*|_v` is at least `-e` times" the `log^+` of its house.
Here with Mathlib's places: for `y ∈ 𝓞 E`, `y ≠ 0`, and every infinite place `v`
(`liouville_inf`; for an embedding `σ : E →+* ℂ`, `liouville_embedding`) and every finite place
`v` (`liouville_fin`, Mathlib's normalization `v(y) = |y|_v^{[E_v:ℚ_p]} ≤ |y|_v`),
`v(y) ≥ exp(-[E:ℚ] log^+ house(y))`.
-/

set_option autoImplicit false
open Real Finset NumberField

namespace CandidateI.Thin.Arith
noncomputable section

variable {E : Type*} [Field E] [NumberField E]

theorem infinitePlace_le_house (w : InfinitePlace E) (x : E) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  exact norm_embedding_le_house x w.embedding

theorem finitePlace_le_one (w : FinitePlace E) (y : 𝓞 E) : w (y : E) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq w]
  exact FinitePlace.norm_le_one (K := E) (v := FinitePlace.maximalIdeal w) (x := y)

/-- `H = max 1 (house y)` satisfies `H = exp(log^+ house y)`. -/
theorem max_house_eq (x : E) : max 1 (house x) = exp (max 0 (Real.log (house x))) := by
  rcases (house_nonneg x).eq_or_lt with h | h
  · rw [← h]
    simp
  · rcases le_total 1 (house x) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (Real.log_nonneg h1), exp_log h]
    · rw [max_eq_left h1, max_eq_left (Real.log_nonpos h.le h1), exp_zero]

/-- The infinite part of the product formula is `≥ 1` for a nonzero algebraic integer. -/
theorem prod_inf_ge_one (y : 𝓞 E) (hy : (y : E) ≠ 0) :
    1 ≤ ∏ w : InfinitePlace E, w (y : E) ^ w.mult := by
  classical
  have pf := prod_abs_eq_one hy
  set T := (FinitePlace.hasFiniteMulSupport hy).toFinset
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _
    (fun w hw => (Set.Finite.mem_toFinset _).mpr hw)] at pf
  have hle : ∏ w ∈ T, w (y : E) ≤ 1 :=
    prod_le_one₀ (fun w _ => (FinitePlace.pos_iff.mpr hy).le) fun w _ => finitePlace_le_one w y
  have hpos : 0 < ∏ w ∈ T, w (y : E) := prod_pos fun w _ => FinitePlace.pos_iff.mpr hy
  have hP : 0 ≤ ∏ w : InfinitePlace E, w (y : E) ^ w.mult :=
    prod_nonneg fun w _ => pow_nonneg (InfinitePlace.pos_iff.mpr hy).le _
  nlinarith

/-- **Liouville at an infinite place**: `v(y) ≥ exp(-[E:ℚ] log^+ house(y))`. -/
theorem liouville_inf (y : 𝓞 E) (hy : (y : E) ≠ 0) (v : InfinitePlace E) :
    exp (-(Module.finrank ℚ E * max 0 (Real.log (house (y : E))))) ≤ v (y : E) := by
  classical
  set Hh := max 1 (house (y : E)) with hHh
  have H1 : 1 ≤ Hh := le_max_left _ _
  have hv : 0 < v (y : E) := InfinitePlace.pos_iff.mpr hy
  have hexp : exp (-(Module.finrank ℚ E * max 0 (Real.log (house (y : E))))) =
      (Hh ^ Module.finrank ℚ E)⁻¹ := by
    rw [hHh, max_house_eq, ← Real.exp_nat_mul, ← exp_neg]
  rw [hexp]
  have P := prod_inf_ge_one y hy
  rw [← Finset.mul_prod_erase univ _ (mem_univ v)] at P
  have rest : ∏ w ∈ univ.erase v, w (y : E) ^ w.mult ≤ Hh ^ Module.finrank ℚ E := by
    calc ∏ w ∈ univ.erase v, w (y : E) ^ w.mult ≤ ∏ w ∈ univ.erase v, Hh ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (InfinitePlace.pos_iff.mpr hy).le _)
            fun w _ => pow_le_pow_left₀ (InfinitePlace.pos_iff.mpr hy).le
              ((infinitePlace_le_house w _).trans (le_max_right _ _)) _
      _ = Hh ^ ∑ w ∈ univ.erase v, w.mult := prod_pow_eq_pow_sum _ _ _
      _ ≤ Hh ^ Module.finrank ℚ E := by
          refine pow_le_pow_right₀ H1 ?_
          rw [← InfinitePlace.sum_mult_eq]
          exact sum_le_sum_of_subset (erase_subset _ _)
  have hHpos : 0 < Hh ^ Module.finrank ℚ E := pow_pos (by linarith) _
  have hvm : (Hh ^ Module.finrank ℚ E)⁻¹ ≤ v (y : E) ^ v.mult := by
    rw [inv_le_iff_one_le_mul₀ hHpos]
    calc 1 ≤ v (y : E) ^ v.mult * ∏ w ∈ univ.erase v, w (y : E) ^ w.mult := P
      _ ≤ v (y : E) ^ v.mult * Hh ^ Module.finrank ℚ E :=
          mul_le_mul_of_nonneg_left rest (pow_nonneg hv.le _)
  rcases le_total (v (y : E)) 1 with h | h
  · exact hvm.trans (pow_le_of_le_one hv.le h InfinitePlace.mult_ne_zero)
  · exact (inv_le_one_of_one_le₀ (one_le_pow₀ H1)).trans h

/-- **Liouville at a complex embedding**: `‖σ y‖ ≥ exp(-[E:ℚ] log^+ house(y))`. -/
theorem liouville_embedding (y : 𝓞 E) (hy : (y : E) ≠ 0) (σ : E →+* ℂ) :
    exp (-(Module.finrank ℚ E * max 0 (Real.log (house (y : E))))) ≤ ‖σ (y : E)‖ := by
  have h := liouville_inf y hy (InfinitePlace.mk σ)
  rwa [InfinitePlace.apply] at h

/-- **Liouville at a finite place** (Mathlib's normalization). -/
theorem liouville_fin (y : 𝓞 E) (hy : (y : E) ≠ 0) (v : FinitePlace E) :
    exp (-(Module.finrank ℚ E * max 0 (Real.log (house (y : E))))) ≤ v (y : E) := by
  classical
  set Hh := max 1 (house (y : E)) with hHh
  have H1 : 1 ≤ Hh := le_max_left _ _
  have hexp : exp (-(Module.finrank ℚ E * max 0 (Real.log (house (y : E))))) =
      (Hh ^ Module.finrank ℚ E)⁻¹ := by
    rw [hHh, max_house_eq, ← Real.exp_nat_mul, ← exp_neg]
  rw [hexp]
  have pf := prod_abs_eq_one hy
  set T := insert v (FinitePlace.hasFiniteMulSupport hy).toFinset
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _
    (fun w hw => mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr hw)),
    ← Finset.mul_prod_erase T _ (mem_insert_self v _)] at pf
  have hle : ∏ w ∈ T.erase v, w (y : E) ≤ 1 :=
    prod_le_one₀ (fun w _ => (FinitePlace.pos_iff.mpr hy).le) fun w _ => finitePlace_le_one w y
  have hinf : ∏ w : InfinitePlace E, w (y : E) ^ w.mult ≤ Hh ^ Module.finrank ℚ E := by
    calc ∏ w : InfinitePlace E, w (y : E) ^ w.mult ≤ ∏ w : InfinitePlace E, Hh ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (InfinitePlace.pos_iff.mpr hy).le _)
            fun w _ => pow_le_pow_left₀ (InfinitePlace.pos_iff.mpr hy).le
              ((infinitePlace_le_house w _).trans (le_max_right _ _)) _
      _ = Hh ^ Module.finrank ℚ E := by rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hv : 0 < v (y : E) := FinitePlace.pos_iff.mpr hy
  have hHpos : 0 < Hh ^ Module.finrank ℚ E := pow_pos (by linarith) _
  have hrest : 0 ≤ ∏ w ∈ T.erase v, w (y : E) :=
    prod_nonneg fun w _ => (FinitePlace.pos_iff.mpr hy).le
  have hP : 0 ≤ ∏ w : InfinitePlace E, w (y : E) ^ w.mult :=
    prod_nonneg fun w _ => pow_nonneg (InfinitePlace.pos_iff.mpr hy).le _
  rw [inv_le_iff_one_le_mul₀ hHpos]
  have h1 : 1 ≤ Hh ^ Module.finrank ℚ E * v (y : E) := by
    calc (1 : ℝ) = (∏ w : InfinitePlace E, w (y : E) ^ w.mult) *
          (v (y : E) * ∏ w ∈ T.erase v, w (y : E)) := pf.symm
      _ ≤ Hh ^ Module.finrank ℚ E * (v (y : E) * 1) := by
          refine mul_le_mul hinf (mul_le_mul_of_nonneg_left hle hv.le)
            (mul_nonneg hv.le hrest) hHpos.le
      _ = Hh ^ Module.finrank ℚ E * v (y : E) := by ring
  linarith [mul_comm (Hh ^ Module.finrank ℚ E) (v (y : E))]

end

end CandidateI.Thin.Arith
