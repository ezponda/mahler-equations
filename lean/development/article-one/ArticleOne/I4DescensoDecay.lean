import ArticleOne.I4DescensoChart
namespace I4Descenso
open NumberField Real Finset
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {Z A : PS} {x w d k : ℕ} {Λ : ℝ} {α : K}

def decay (r : ℝ) := max 0 (-log r)
theorem decayNonneg (r : ℝ) : 0 ≤ decay r := le_max_left _ _
theorem decayPos {r : ℝ} (pos : 0 < r) (lt : r < 1) : 0 < decay r :=
  (neg_pos.mpr (log_neg pos lt)).trans_le (le_max_right _ _)

def contracting (α : K) (ne : α ≠ 0) :=
  (FinitePlace.hasFiniteMulSupport ne).toFinset.filter (fun v => v α < 1)

theorem memContracting (ne : α ≠ 0) (v : FinitePlace K) :
    v ∈ contracting α ne ↔ v α < 1 := by
  rw [contracting,mem_filter]
  exact ⟨And.right,fun lt => ⟨(FinitePlace.hasFiniteMulSupport ne).mem_toFinset.mpr lt.ne,lt⟩⟩

theorem coverContracting (ne : α ≠ 0) (v : FinitePlace K) (gt : 1 < v α⁻¹) :
    v ∈ contracting α ne := by
  rw [memContracting]
  rw [map_inv₀] at gt
  exact (one_lt_inv₀ (map_pos_of_ne_zero v ne)).mp gt

def aggregate (α : K) (ne : α ≠ 0) :=
  (∑ v : InfinitePlace K, (v.mult:ℝ)*decay (v α)) +
    ∑ v ∈ contracting α ne, decay (v α)

theorem aggregatePos (ne : α ≠ 0) (existsV : ∃ v : Place K, mag v α < 1) :
    0 < aggregate α ne := by
  have a (v : InfinitePlace K) (_ : v ∈ univ) : 0 ≤ (v.mult:ℝ)*decay (v α) :=
    mul_nonneg (Nat.cast_nonneg _) (decayNonneg _)
  have b (v : FinitePlace K) (_ : v ∈ contracting α ne) : 0 ≤ decay (v α) := decayNonneg _
  obtain ⟨v,hv⟩ := existsV
  have p := decayPos (mag_pos v ne) hv
  unfold aggregate
  cases v with
  | inl v =>
    exact add_pos_of_pos_of_nonneg (sum_pos' a ⟨v,mem_univ _,mul_pos
      (by exact_mod_cast (InfinitePlace.mult_pos (w := v))) p⟩) (sum_nonneg b)
  | inr v =>
    exact add_pos_of_nonneg_of_pos (sum_nonneg a) (sum_pos' b ⟨v,(memContracting ne v).mpr hv,p⟩)

theorem tailCeiling (ne : α ≠ 0) (k : ℕ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ v : Place K, mag v α < 1 → tailFactor (mag v α) k ≤ T := by
  let V := (univ : Finset (InfinitePlace K)).disjSum (contracting α ne)
  let f := fun v : Place K => |tailFactor (mag v α) k|
  refine ⟨∑ v ∈ V, f v,sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro v hv
  refine (le_abs_self _).trans (single_le_sum (f := f) (fun _ _ => abs_nonneg _) ?_)
  cases v with
  | inl v => exact inl_mem_disjSum.mpr (mem_univ _)
  | inr v => exact inr_mem_disjSum.mpr ((memContracting ne v).mpr hv)

theorem localLog {r B : ℝ} (p : 0 < r) (lt : r < 1) (q : ℕ) :
    exp B*r^q = exp (B-(q:ℝ)*decay r) := by
  rw [decay,max_eq_right (neg_nonneg.mpr (log_neg p lt).le)]
  rw [mul_neg,sub_neg_eq_add,exp_add,exp_nat_mul,exp_log p]
end
end I4Descenso
