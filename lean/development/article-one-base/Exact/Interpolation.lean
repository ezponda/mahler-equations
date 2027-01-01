import Exact.WindowRecovery

/-! Interpolation on the original (unscaled) sampling set. Separation
pays for the coefficient norms even when the locations vary with the row. -/
noncomputable section
namespace ArticleI
open Polynomial
open Finset (univ mem_univ mem_erase)
open scoped Classical
variable {I : Type} [Fintype I]

def cardinalPoly (x : I → ℂ) (i : I) (t : Finset I) : Polynomial ℂ :=
  ∏ j ∈ t, (X-C (x j))*C ((x i-x j)⁻¹)

omit [Fintype I] in
theorem cardinalDegree (x : I → ℂ) (i : I) (t : Finset I) :
    (cardinalPoly x i t).natDegree ≤ t.card := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ t, (1:ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      apply natDegree_mul_le.trans
      simp
    _ = _ := by simp

theorem cardinalEval {x : I → ℂ} (inj : Function.Injective x) (i j : I) :
    eval (x j) (cardinalPoly x i (univ.erase i)) = if i = j then 1 else 0 := by
  rw [cardinalPoly,eval_prod]
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro k hk
    simp [eval_mul,sub_ne_zero.mpr (inj.ne (mem_erase.mp hk).1.symm)]
  rw [if_neg e]
  exact Finset.prod_eq_zero (mem_erase.mpr ⟨Ne.symm e,mem_univ j⟩) (by simp)

omit [Fintype I] in
theorem cardinalBound {x : I → ℂ} {B : ℝ} (pos : 0 ≤ B)
    (sep : ∀ i j, j ≠ i → (1+‖x j‖)*‖(x i-x j)⁻¹‖ ≤ B)
    (i : I) (t : Finset I) (hi : i ∉ t) (k : ℕ) :
    ‖(cardinalPoly x i t).coeff k‖ ≤ B^t.card := by
  induction t using Finset.induction_on generalizing k with
  | empty => simp [cardinalPoly,coeff_one];split <;> simp
  | @insert j t hj ih =>
    have ne : i ≠ j := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
    have h : i ∉ t := fun v => hi (Finset.mem_insert.mpr (Or.inr v))
    let A := cardinalPoly x i t
    have d : ‖(A*X).coeff k‖ ≤ B^t.card := by
      cases k with
      | zero => simp [show 0 ≤ B^t.card by positivity]
      | succ k => rw [coeff_mul_X];exact ih h _
    have id : cardinalPoly x i (insert j t) =
        (A*X-A*C (x j))*C ((x i-x j)⁻¹) := by
      rw [cardinalPoly,Finset.prod_insert hj]
      unfold A cardinalPoly
      ring
    rw [id,coeff_mul_C,coeff_sub,coeff_mul_C,norm_mul,Finset.card_insert_of_notMem hj,pow_succ]
    have z : ‖(A*X).coeff k - A.coeff k*x j‖ ≤ B^t.card*(1+‖x j‖) := by
      rw [mul_add,mul_one]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add d (mul_le_mul_of_nonneg_right (ih h _) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right z (norm_nonneg _)).trans (by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left (sep i j ne.symm) (by positivity))

theorem coefficientRecovery {x : I → ℂ} (inj : Function.Injective x)
    {B : ℝ} (pos : 0 ≤ B) (sep : ∀ i j, j ≠ i → (1+‖x j‖)*‖(x i-x j)⁻¹‖ ≤ B)
    (k : ℕ) :
    ∃ c : I → ℂ, (∀ i, ‖c i‖ ≤ B^(Fintype.card I-1)) ∧
      ∀ P : Polynomial ℂ, P.natDegree < Fintype.card I →
        ∑ i, c i * P.eval (x i) = P.coeff k := by
  let L (i : I) := cardinalPoly x i (univ.erase i)
  refine ⟨fun i => (L i).coeff k,fun i => ?_,fun P hp => ?_⟩
  · simpa [L] using cardinalBound pos sep i (univ.erase i) (by simp) k
  let Q := ∑ i, L i*C (P.eval (x i))
  have b : Q.natDegree ≤ Fintype.card I - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans
    simpa [L] using cardinalDegree x i (univ.erase i)
  have e : Q = P := by
    apply eq_of_natDegree_lt_card_of_eval_eq Q P inj _ (by omega)
    intro j
    simp [Q,L,eval_finsetSum,cardinalEval inj]
  conv_rhs => rw [← e]
  unfold Q
  rw [finsetSum_coeff]
  simp [coeff_mul_C]
end ArticleI
