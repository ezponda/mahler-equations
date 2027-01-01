import ArticleOne.I4Dispersa
noncomputable section
namespace I4Dispersa
open Finset
def Good (H c : ℕ) (s : Finset ℕ) :=
  (∀ x ∈ s, c*H < x) ∧ ∀ x ∈ s, ∀ y ∈ s, y < x → c*y < x

theorem larger {A B : Finset ℕ} {u v H c d g x : ℕ}
    (hb : B.card ≤ d) (hv : v ≤ H) (hg : 1 ≤ g) (hc : g*(d+1) ≤ c)
    (good : Good H c B) (big : c*H < x)
    (sep : ∀ y ∈ B, y < x ∧ x ≤ g*(x-y)) (hx : x ∈ A) :
    v + ∑ y ∈ B, y < u + ∑ y ∈ A, y := by
  have xa : x ≤ ∑ y ∈ A, y := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
  have cv : c*v < x := lt_of_le_of_lt (Nat.mul_le_mul_left c hv) big
  by_cases ne : B.Nonempty
  · let y := B.max' ne
    have hy : y ∈ B := B.max'_mem ne
    let T := B.erase y
    have rest : c * (∑ z ∈ T, z) ≤ d*y := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _z ∈ T, y := by
          apply sum_le_sum
          intro z hz
          obtain ⟨neq,mem⟩ := mem_erase.mp hz
          exact (good.2 y hy z mem (lt_of_le_of_ne (le_max' _ _ mem) neq)).le
        _ = T.card*y := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans hb)
    obtain ⟨lt,gap⟩ := sep y hy
    have small : c * (v + ∑ z ∈ T, z) < c*(x-y) := by
      calc
        _ < (d+1)*x := by nlinarith [Nat.mul_le_mul_left d lt.le]
        _ ≤ (d+1)*(g*(x-y)) := Nat.mul_le_mul_left _ gap
        _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (x-y) hc]
    have cost := Nat.lt_of_mul_lt_mul_left small
    have split : (∑ z ∈ T, z) + y = ∑ z ∈ B, z := sum_erase_add _ _ hy
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    have one : 1 ≤ c := by nlinarith
    nlinarith

theorem uniqueGood {A B : Finset ℕ} {u v H c d g : ℕ}
    (ha : A.card ≤ d) (hb : B.card ≤ d) (hu : u ≤ H) (hv : v ≤ H)
    (hg : 1 ≤ g) (hc : g*(d+1) ≤ c) (ga : Good H c A) (gb : Good H c B)
    (gap : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, y < x → x ≤ g*(x-y))
    (eq : u + ∑ x ∈ A, x = v + ∑ x ∈ B, x) : A = B ∧ u = v := by
  have e : u + ∑ x ∈ A \ B, x = v + ∑ x ∈ B \ A, x := by
    have ea := sum_sdiff (inter_subset_left (s₁ := A) (s₂ := B)) (f := id)
    have eb := sum_sdiff (inter_subset_left (s₁ := B) (s₂ := A)) (f := id)
    have reduce (X Y : Finset ℕ) : X \ (X ∩ Y) = X \ Y := by ext; simp
    rw [reduce] at ea
    rw [reduce, inter_comm B A] at eb
    simp only [id_eq] at ea eb
    omega
  have sub {X Y : Finset ℕ} (h : Good H c X) : Good H c (X \ Y) :=
    ⟨fun x hx => h.1 x (mem_sdiff.mp hx).1,fun x hx y hy =>
      h.2 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1⟩
  by_cases same : A = B
  · subst B
    exact ⟨rfl, Nat.add_right_cancel eq⟩
  have ne : ((A \ B) ∪ (B \ A)).Nonempty := by
    by_contra! h
    apply same
    ext x
    have := show x ∉ (A \ B) ∪ (B \ A) by simp [h]
    simp at this
    tauto
  let x := ((A \ B) ∪ (B \ A)).max' ne
  have mx := max'_mem _ ne
  rcases mem_union.mp mx with l | r
  · have h := mem_sdiff.mp l
    apply False.elim
    apply (larger (u := u) ((card_le_card sdiff_subset).trans hb) hv hg hc
      (sub (Y := A) gb) (ga.1 x h.1) _ l).ne e.symm
    intro y hy
    have lt := lt_of_le_of_ne (le_max' _ y (mem_union_right (A \ B) hy))
      (show y ≠ x from fun he => h.2 (by rw [← show y = ((A \ B) ∪ (B \ A)).max' ne from he]; exact (mem_sdiff.mp hy).1))
    exact ⟨lt,gap _ (mem_union_left _ h.1) _ (mem_union_right _ (mem_sdiff.mp hy).1) lt⟩
  · have h := mem_sdiff.mp r
    apply False.elim
    apply (larger (u := v) ((card_le_card sdiff_subset).trans ha) hu hg hc
      (sub (Y := B) ga) (gb.1 x h.1) _ r).ne e
    intro y hy
    have lt := lt_of_le_of_ne (le_max' _ y (mem_union_left (B \ A) hy))
      (show y ≠ x from fun he => h.2 (by rw [← show y = ((A \ B) ∪ (B \ A)).max' ne from he]; exact (mem_sdiff.mp hy).1))
    exact ⟨lt,gap _ (mem_union_right _ h.1) _ (mem_union_left _ (mem_sdiff.mp hy).1) lt⟩
end I4Dispersa
