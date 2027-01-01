import Core.TwoStable174
import Mathlib.RingTheory.Valuation.Basic

namespace II174.Dense
variable {C Ω Γ : Type} [Field C] [Field Ω] [Algebra C Ω]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation Ω Γ)

def Close (F : IntermediateField C Ω) (r : Γ) (u : Ω) : Prop :=
  ∀ n : ℕ, ∃ z ∈ F, v (u-z) ≤ r^n

variable {v} {F L : IntermediateField C Ω} {r : Γ} {u w : Ω}

theorem exactClose (hu : u ∈ F) : Close v F r u :=
  fun _ => ⟨u,hu,by rw [sub_self,map_zero]; exact zero_le⟩

theorem Close.add (hu : Close v F r u) (hw : Close v F r w) : Close v F r (u+w) := by
  intro n
  obtain ⟨a,ha,ea⟩ := hu n
  obtain ⟨b,hb,eb⟩ := hw n
  exact ⟨a+b,F.add_mem ha hb,by rw [add_sub_add_comm];exact v.map_add_le ea eb⟩

variable (hr : r ≠ 0) (small : r < 1)
    (bound : ∀ x ∈ L, x ≠ 0 → ∃ n : ℕ, r^n ≤ v x)

include hr small bound in
private theorem precise (hu : Close v F r u) (um : u ∈ L) (un : u ≠ 0) (n : ℕ) :
    ∃ a ∈ F, v (u-a) ≤ r^n ∧ v a = v u := by
  obtain ⟨k,hk⟩ := bound u um un
  obtain ⟨a,ha,h⟩ := hu (max n k + 1)
  have rp : 0 < r := lt_of_le_of_ne (zero_le) hr.symm
  have E : v (u-a) < r^(max n k) :=
    h.trans_lt (by rw [pow_succ];simpa using mul_lt_mul_of_pos_left small (pow_pos rp (max n k)))
  have D (j : ℕ) (hj : j ≤ max n k) := E.trans_le
    (pow_le_pow_of_le_one (zero_le) small.le hj)
  refine ⟨a,ha,(D n (le_max_left _ _)).le,?_⟩
  apply v.map_eq_of_sub_lt
  rw [v.map_sub_swap]
  exact (D k (le_max_right _ _)).trans_le hk

include hr small bound in
theorem Close.mul (um : u ∈ L) (wm : w ∈ L) (hu : Close v F r u) (hw : Close v F r w) :
    Close v F r (u*w) := by
  by_cases un : u = 0
  · rw [un,zero_mul]; exact exactClose F.zero_mem
  by_cases wn : w = 0
  · rw [wn,mul_zero]; exact exactClose F.zero_mem
  intro n
  obtain ⟨i,hi⟩ := bound _ (L.inv_mem um) (inv_ne_zero un)
  obtain ⟨j,hj⟩ := bound _ (L.inv_mem wm) (inv_ne_zero wn)
  obtain ⟨a,ha,ea,av⟩ := precise hr small bound hu um un (n+j)
  obtain ⟨b,hb,eb⟩ := hw (n+i)
  refine ⟨a*b,F.mul_mem ha hb,?_⟩
  rw [show u*w-a*b = (u-a)*w + (w-b)*a by ring]
  apply v.map_add_le
  · rw [map_mul]
    rw [pow_add] at ea
    rw [v.map_inv] at hj
    exact (mul_le_mul_of_nonneg_right (ea.trans (mul_le_mul_of_nonneg_left hj (zero_le)))
      (zero_le)).trans_eq (inv_mul_cancel_right₀ ((map_ne_zero v).mpr wn) _)
  · rw [map_mul,av]
    rw [pow_add] at eb
    rw [v.map_inv] at hi
    exact (mul_le_mul_of_nonneg_right (eb.trans (mul_le_mul_of_nonneg_left hi (zero_le)))
      (zero_le)).trans_eq (inv_mul_cancel_right₀ ((map_ne_zero v).mpr un) _)

include hr small bound in
theorem Close.inv (um : u ∈ L) (hu : Close v F r u) : Close v F r (u⁻¹) := by
  by_cases un : u = 0
  · rw [un,inv_zero]; exact exactClose F.zero_mem
  intro n
  obtain ⟨i,hi⟩ := bound u um un
  obtain ⟨a,ha,ea,av⟩ := precise hr small bound hu um un (n+i+i)
  have vn : v u ≠ 0 := (map_ne_zero v).mpr un
  have an : a ≠ 0 := by intro e; apply vn;rw [← av,e,map_zero]
  refine ⟨a⁻¹,F.inv_mem ha,?_⟩
  rw [show u⁻¹-a⁻¹ = (a-u)/(u*a) by field_simp, map_div₀,map_mul,av,v.map_sub_swap]
  rw [div_le_iff₀ (mul_pos (lt_of_le_of_ne (zero_le) vn.symm) (lt_of_le_of_ne (zero_le) vn.symm))]
  rw [pow_add,pow_add,mul_assoc] at ea
  exact ea.trans (mul_le_mul_of_nonneg_left (mul_le_mul hi hi (zero_le) (zero_le)) (zero_le))

include hr small in
theorem adjoin (x y : Ω) (bound : ∀ u ∈ IntermediateField.adjoin C ({x,y} : Set Ω), u ≠ 0 →
    ∃ n : ℕ, r^n ≤ v u) (hy : Close v (IntermediateField.adjoin C ({x} : Set Ω)) r y)
    (u : Ω) (hu : u ∈ IntermediateField.adjoin C ({x,y} : Set Ω)) :
    Close v (IntermediateField.adjoin C ({x} : Set Ω)) r u := by
  induction hu using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | he
    · exact exactClose (IntermediateField.mem_adjoin_simple_self _ _)
    · rw [Set.mem_singleton_iff.mp he];exact hy
  | algebraMap c => exact exactClose (IntermediateField.algebraMap_mem _ _)
  | add _ _ _ _ h k => exact h.add k
  | inv _ hm h => exact Close.inv hr small bound hm h
  | mul _ _ hm hn h k => exact Close.mul hr small bound hm hn h k

end II174.Dense
