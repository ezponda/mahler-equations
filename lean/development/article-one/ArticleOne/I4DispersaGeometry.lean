import ArticleOne.I4DispersaRepresentation
noncomputable section
namespace I4Dispersa
open Finset
open scoped Classical
variable {k ι : Type} [Field k] {N j H c U : ℕ}

def Bad (H c U : ℕ) (r : Multiset ℕ) (x : ℕ) :=
  x ≤ c*H ∨ U < x ∨ ∃ y ∈ r, x ≤ c*y ∧ y ≤ c*x
def Safe (H c U : ℕ) (m : Multiset ℕ) :=
  ∀ x ∈ m, ¬ Bad H c U (m.erase x) x

theorem geometry (hc : 1 ≤ c) (m : Multiset ℕ) (ok : Safe H c U m) :
    m.Nodup ∧ Good H c m.toFinset ∧ m.sum ≤ m.card*U := by
  have large (x : ℕ) : x ≤ c*x := by simpa using Nat.mul_le_mul_right x hc
  have bound (x) (hx : x ∈ m) : x ≤ U :=
    le_of_not_gt fun h => ok x hx (.inr (.inl h))
  have nd : m.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro x
    by_contra! h
    have mem : x ∈ m := Multiset.count_pos.mp (by omega)
    have mem' : x ∈ m.erase x := Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
    exact ok x mem (.inr (.inr ⟨x,mem',large _,large _⟩))
  refine ⟨nd,⟨?_,?_⟩,?_⟩
  · intro x hx
    exact lt_of_not_ge fun h => ok x (Multiset.mem_toFinset.mp hx) (.inl h)
  · intro x hx y hy lt
    exact lt_of_not_ge fun h => ok x (Multiset.mem_toFinset.mp hx)
      (.inr (.inr ⟨y,(Multiset.mem_erase_of_ne lt.ne).mpr (Multiset.mem_toFinset.mp hy),
      h,lt.le.trans (large x)⟩))
  · have le := sum_le_sum (s := m.toFinset) (f := id) (g := fun _ => U)
      (fun x hx => bound x (Multiset.mem_toFinset.mp hx))
    simpa [Finset.sum,Multiset.dedup_eq_self.mpr nd,Finset.card] using le

theorem supported (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k)
    (v : Fin N → ι → k) (h : (j.factorial : k) ≠ 0)
    (m : Multiset ℕ) (hm : m ∈ kept a c v) (x : ℕ) (hx : x ∈ m) :
    ∃ n : Fin N, n.val = x ∧ v n ≠ 0 := by
  obtain ⟨hm,nz⟩ := mem_filter.mp hm
  obtain ⟨y,_,rfl⟩ := mem_image.mp hm
  obtain ⟨s,_,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨L,hl⟩ := row a c v y s h
  refine ⟨y s,rfl,fun e => ?_⟩
  have := hl (y s)
  simp [e,nz] at this
end I4Dispersa
