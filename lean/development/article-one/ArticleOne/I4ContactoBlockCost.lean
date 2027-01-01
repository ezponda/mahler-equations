import ArticleOne.I4ContactoBlock
open ArticleI ArticleI.Manuscript Finset Real Filter
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {ι : Type} [Fintype ι] {S : Alphabet} {Y ε : ℝ} {β : ι → ℝ}

theorem blockCost (D : ι → ℕ) (v : ι → ℤ) (T : Finset (Option ι))
    (p : ∀ i, 0 < D i) (sm : ∀ i, (D i).primeFactors ⊆ S)
    (nz : ∀ i ∈ T, signed D v i ≠ 0) (one : 1 ≤ Y)
    (up : ∀ i : ι, some i ∈ T → ((signed D v (some i)).natAbs:ℝ) ≤ Y)
    (low : ∀ i, Y^(β i) ≤ D i) (le : ∀ i, β i ≤ 1) (ep : 0 ≤ ε)
    (r : ((value D v).natAbs:ℝ) ≤ Y^ε) :
    ((∏ x ∈ T, outsideBandMass S (signed D v x).natAbs : ℕ) : ℝ) ≤
      Y^(ε+∑ i, (1-β i)) := by
  let w : Option ι → ℝ := fun x => Option.elim x ε (fun i => 1-β i)
  have py : 0 < Y := by linarith
  have b (x) (hx : x ∈ T) : (outsideBandMass S (signed D v x).natAbs:ℝ) ≤ Y^(w x) := by
    have h := nz x hx
    cases x with
    | none =>
      refine le_trans (Nat.cast_le.mpr (windowOutsideMassLe S (Int.natAbs_pos.mpr h))) ?_
      simpa [signed,w] using r
    | some i =>
      have vi : 0 < (v i).natAbs := Int.natAbs_pos.mpr (left_ne_zero_of_mul h)
      have e : (signed D v (some i)).natAbs = (v i).natAbs*D i := by simp [signed,Int.natAbs_mul]
      rw [e,windowOutsideMassMultiply S vi (p i) (sm i)]
      refine le_trans (Nat.cast_le.mpr (windowOutsideMassLe S vi)) ?_
      change _ ≤ Y^(1-β i)
      rw [rpow_sub py,rpow_one,le_div_iff₀ (rpow_pos_of_pos py _)]
      refine (mul_le_mul_of_nonneg_left (low i) (Nat.cast_nonneg _)).trans ?_
      specialize up i hx
      rwa [e,Nat.cast_mul] at up
  rw [Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) b).trans ?_
  rw [← rpow_sum_of_pos py]
  apply rpow_le_rpow_of_exponent_le one
  have h : ∑ i ∈ T, w i ≤ ∑ i, w i := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    cases i with
    | none => exact ep
    | some i => exact sub_nonneg.mpr (le i)
  rw [Fintype.sum_option] at h
  exact h
