import WindowProjection
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-! Uniform norm of the coefficient extractor for separated scaled nodes. -/
noncomputable section
namespace ArticleI.Manuscript
open Finset Matrix

/-- For distinct nodes in a fixed bounded interval with a positive
separation, the sum of absolute interpolation weights is uniformly
bounded. The bound precedes the choice of nodes. -/
theorem boundedProjectionWeights (D : ℕ) (k : Fin (D+1)) (δ : ℝ) (positive : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin (D+1) → ℝ, (∀ i, u i ∈ Set.Icc 1 2) →
      (∀ i j, i ≠ j → δ ≤ ‖u i-u j‖) →
      ∃ l : Fin (D+1) → ℝ, (∑ i, ‖l i‖) ≤ C ∧
        ∀ e : Fin (D+1), (∑ i, l i*(u i)^e.val) = if e = k then 1 else 0 := by
  let I := Fin (D+1)
  let box : Set (I → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 1 2)
  let gaps : Set (I → ℝ) :=
    ⋂ i : I, ⋂ j : I, ⋂ _ : i ≠ j, {u | δ ≤ ‖u i-u j‖}
  let nodes := box ∩ gaps
  have closedGaps : IsClosed gaps := by
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const ((continuous_apply i).sub (continuous_apply j)).norm
  have cp : IsCompact nodes :=
    (isCompact_univ_pi (fun _ : I => isCompact_Icc (α := ℝ))).inter_right closedGaps
  let V (u : I → ℝ) := (vandermonde u).transpose
  let w (u : I → ℝ) (i : I) := (V u)⁻¹ i k
  let cost (u : I → ℝ) := ∑ i, ‖w u i‖
  have Vcont : Continuous V := by
    apply continuous_matrix
    intro i j
    change Continuous (fun u : I → ℝ => (u j)^i.val)
    exact (continuous_apply j).pow _
  have unit (u : I → ℝ) (hu : u ∈ nodes) : (V u).det ≠ 0 := by
    rw [show (V u).det = (vandermonde u).det from det_transpose _]
    apply det_vandermonde_ne_zero_iff.mpr
    intro i j eq
    by_contra ne
    have hg : δ ≤ ‖u i-u j‖ := Set.mem_iInter.mp
      (Set.mem_iInter.mp (Set.mem_iInter.mp hu.2 i) j) ne
    rw [eq,sub_self,norm_zero] at hg
    exact positive.not_ge hg
  have costCont : ContinuousOn cost nodes := by
    intro u hu
    have inverse : ContinuousAt (fun x => (V x)⁻¹) u := by
      apply (continuousAt_matrix_inv (V u) ?_).comp Vcont.continuousAt
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (unit u hu)
    apply ContinuousAt.continuousWithinAt
    have entry (i : I) : ContinuousAt (fun x => ‖w x i‖) u :=
      ((continuous_apply_apply i k).continuousAt.comp inverse).norm
    have finite (T : Finset I) : ContinuousAt (fun x => ∑ i ∈ T, ‖w x i‖) u := by
      classical
      induction T using Finset.induction_on with
      | empty => simpa only [sum_empty] using (continuousAt_const : ContinuousAt (fun _ : I → ℝ => (0:ℝ)) u)
      | insert i T hi ih =>
        simp only [sum_insert hi]
        exact (entry i).add ih
    exact finite univ
  obtain ⟨C,hC⟩ := cp.bddAbove_image costCont
  refine ⟨max C 0,le_max_right _ _,fun u hb hg => ?_⟩
  have mem : u ∈ nodes := ⟨fun i _ => hb i,
    Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr (hg i j)⟩
  refine ⟨w u,(hC ⟨u,mem,rfl⟩).trans (le_max_left _ _),fun e => ?_⟩
  have inverse := congrArg (fun A : Matrix I I ℝ => A e k)
    (mul_nonsing_inv (V u) (isUnit_iff_ne_zero.mpr (unit u mem)))
  simpa [w,V,Matrix.mul_apply,Matrix.vandermonde_apply,Matrix.one_apply,mul_comm] using inverse

/-- The window uses the unscaled multipliers. Dividing the extracted
weight by the selected power of the scale recovers the coefficient in
the original variable with the same uniform norm bound. -/
theorem boundedScaledProjectionWeights (D : ℕ) (k : Fin (D+1)) (δ : ℝ) (positive : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ) (u : Fin (D+1) → ℝ), 1 ≤ U →
      (∀ i, u i/U ∈ Set.Icc 1 2) →
      (∀ i j, i ≠ j → δ ≤ ‖u i/U-u j/U‖) →
      ∃ l : Fin (D+1) → ℝ, (∑ i, ‖l i‖) ≤ C ∧
        ∀ e : Fin (D+1), (∑ i, l i*(u i)^e.val) = if e = k then 1 else 0 := by
  obtain ⟨C,hC,get⟩ := boundedProjectionWeights D k δ positive
  refine ⟨C,hC,fun U u large hu sep => ?_⟩
  have Upos : 0 < U := zero_lt_one.trans_le large
  obtain ⟨w,weight,eq⟩ := get (fun i => u i/U) hu sep
  refine ⟨fun i => w i/U^k.val,?_,?_⟩
  · apply le_trans _ weight
    apply sum_le_sum
    intro i _
    rw [norm_div,Real.norm_of_nonneg (pow_nonneg Upos.le _)]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ large)
  · intro e
    have factor (i : Fin (D+1)) :
        (w i/U^k.val)*(u i)^e.val = (U^e.val/U^k.val)*(w i*(u i/U)^e.val) := by
      rw [div_pow]
      field_simp [Upos.ne']
    simp_rw [factor, ← mul_sum, eq e]
    by_cases h : e = k
    · simp [h,Upos.ne']
    · simp [h]

end ArticleI.Manuscript
