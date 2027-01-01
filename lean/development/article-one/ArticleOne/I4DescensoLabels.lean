import ArticleOne.I4DescensoExtract
namespace I4Descenso
open Finset PowerSeries
noncomputable section
variable {N : ℕ}
abbrev Slots (N : ℕ) := Finset (Fin N)

structure Layout (N B D : ℕ) where
  P : Slots N
  M : Slots N
  dis : Disjoint P M
  d : Fin N
  h : Fin N
  dh : d ≠ h
  fresh : d ∉ P ∪ M
  off : h ∉ P ∪ M
  boxes : Slots N
  num : boxes.card ≤ B
  copies : ((P ∪ M) \ boxes).card ≤ D

variable {B D : ℕ}
namespace Layout
variable (L : Layout N B D)

def active (a : Fin N → ℕ) := (L.P ∪ L.M).filter fun k => a k ≠ 0
def terms (a : Fin N → ℕ) (x n : ℕ) :=
  if x = n then L.active a else insert L.h (L.active a)
def signed (a : Fin N → ℕ) (x n : ℕ) (k : Fin N) : ℤ :=
  if k = L.d then -(x:ℤ) else if k = L.h then (x:ℤ)-n else a k

theorem read (a : Fin N → ℕ) (x n : ℕ) {k : Fin N} (hk : k ∈ L.P ∪ L.M) :
    L.signed a x n k = a k := by
  simp [signed,ne_of_mem_of_not_mem hk L.fresh,ne_of_mem_of_not_mem hk L.off]

theorem sums (a : Fin N → ℕ) (x n i : ℕ) (hi : i ≤ n)
    (pa : ∑ k ∈ L.P, a k = i) (ma : ∑ k ∈ L.M, a k = n-i) :
    L.d ∉ L.terms a x n ∧
    ∑ k ∈ L.terms a x n, L.signed a x n k = x ∧
    ∑ k ∈ L.P.filter (fun k => a k ≠ 0), L.signed a x n k = i := by
  have equ (s : Slots N) (sub : s ⊆ L.P ∪ L.M) :
      ∑ k ∈ s.filter (fun k => a k ≠ 0), L.signed a x n k = ((∑ k ∈ s, a k : ℕ):ℤ) := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ k ∈ s.filter (fun k => a k ≠ 0), (a k : ℤ) :=
        sum_congr rfl fun k hk => L.read a x n (sub (mem_filter.mp hk).1)
      _ = _ := sum_subset (filter_subset _ _) fun k hk hn => by
        have : a k = 0 := by_contra fun h => hn (mem_filter.mpr ⟨hk,h⟩)
        simp [this]
  have total : ∑ k ∈ L.active a, L.signed a x n k = n := by
    unfold active
    rw [equ _ (Subset.refl _),sum_union L.dis,pa,ma,Nat.add_sub_of_le hi]
  have hd : L.d ∉ L.active a := fun h => L.fresh (mem_filter.mp h).1
  have hh : L.h ∉ L.active a := fun h => L.off (mem_filter.mp h).1
  refine ⟨by unfold terms; split <;> simp [hd,L.dh],?_,by rw [equ _ subset_union_left,pa]⟩
  unfold terms
  split
  · next e => rw [total,e]
  · rw [sum_insert hh,total]
    simp [signed,L.dh.symm]

def kind (k : Fin N) : Fin 3 :=
  if k = L.d ∨ k = L.h then 2 else if k ∈ L.boxes then 0 else 1

theorem quotas (a : Fin N → ℕ) (x n : ℕ) (j : Fin 3) :
    ((insert L.d (L.terms a x n)).filter (fun k => L.kind k = j)).card ≤
    (if j = 0 then B else if j = 1 then D else 2) := by
  have aux (k : Fin N) (hk : k ∈ insert L.d (L.terms a x n)) :
      k = L.d ∨ k = L.h ∨ k ∈ L.P ∪ L.M := by
    unfold terms active at hk
    split at hk <;> simp only [mem_insert,mem_filter] at hk <;> tauto
  have sub (j : Fin 3) :
      (insert L.d (L.terms a x n)).filter (fun k => L.kind k = j) ⊆
        if j = 0 then L.boxes else if j = 1 then (L.P ∪ L.M) \ L.boxes else {L.d,L.h} := by
    intro k hk
    obtain ⟨h,e⟩ := mem_filter.mp hk
    have := aux k h
    subst j
    unfold kind
    split_ifs <;> simp_all
  apply (card_le_card (sub j)).trans
  split_ifs
  · exact L.num
  · exact L.copies
  · exact le_trans (card_insert_le _ _) (by simp)

end Layout
end
end I4Descenso
