import ArticleOne.I4DispersaPiece
noncomputable section
namespace I4Dispersa
open Finset
open scoped Classical
variable {k ι : Type} [Field k] {j N : ℕ}

def deletions (m : Multiset ℕ) := m.toFinset.image (fun i => m.erase i)

theorem deletionCount (T rows : Finset (Multiset ℕ)) (size : ∀ m ∈ T, m.card = j) :
    (∑ r ∈ rows, (T.filter fun m => r ∈ deletions m).card) ≤ j*T.card := by
  have count (S : Finset (Multiset ℕ)) (p : Multiset ℕ → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ m ∈ S, if p m then (1 : ℕ) else 0 := by rw [← sum_filter]; simp
  simp only [count]
  rw [sum_comm]
  rw [mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro m hm
  rw [← count,← size m hm]
  exact (card_le_card (show (rows.filter fun r => r ∈ deletions m) ⊆ deletions m
    from fun _ h => (mem_filter.mp h).2)).trans (card_image_le.trans (Multiset.toFinset_card_le m))

theorem bagUpdate (x : Fin j → Fin N) (s : Fin j) (n : Fin N) :
    bag (Function.update x s n) = n.val ::ₘ (bag x).erase (x s).val := by
  have split (y : Fin j → Fin N) : bag y =
      (y s).val ::ₘ ((univ.erase s).val.map (fun i => (y i).val)) := by
    unfold bag
    have e : (univ : Finset (Fin j)).val = s ::ₘ (univ.erase s).val := by
      rw [Finset.erase_val,Multiset.cons_erase (Finset.mem_val.mpr (mem_univ _))]
    rw [e,Multiset.map_cons]
  rw [split,split x,Function.update_self,Multiset.erase_cons_head]
  congr 1
  apply Multiset.map_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_erase.mp (Finset.mem_val.mp hi)).1]

theorem deletionRow (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k)
    (v : Fin N → ι → k) (h : (j.factorial : k) ≠ 0)
    (r : Multiset ℕ) (active : ∃ m ∈ bags j N, W a c v m ≠ 0 ∧ r ∈ deletions m) :
    ∃ L : (ι → k) →ₗ[k] k, L ≠ 0 ∧ ∀ n : Fin N,
      W a c v (n.val ::ₘ r) ≠ 0 ↔ L (v n) ≠ 0 := by
  obtain ⟨m,hm,nz,hr⟩ := active
  obtain ⟨x,_,rfl⟩ := mem_image.mp hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨s,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hi)
  obtain ⟨L,hl⟩ := row a c v x s h
  refine ⟨L,?_,fun n => by rw [← bagUpdate]; exact hl n⟩
  intro e
  have eq := hl (x s)
  simp [e,nz] at eq
def kept (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k) (v : Fin N → ι → k) :=
  (bags j N).filter (fun m => W a c v m ≠ 0)

def addIndex (r : Multiset ℕ) (n : Fin N) := n.val ::ₘ r

theorem actualRow (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k)
    (v : Fin N → ι → k) (h : (j.factorial : k) ≠ 0)
    (r : Multiset ℕ) (active : r ∈ (kept a c v).biUnion deletions) :
    ∃ L : (ι → k) →ₗ[k] k, L ≠ 0 ∧
      ((kept a c v).filter fun m => r ∈ deletions m) =
        (univ.filter fun n : Fin N => L (v n) ≠ 0).image (addIndex r) := by
  obtain ⟨m,hm,hr⟩ := mem_biUnion.mp active
  have act : ∃ m ∈ bags j N, W a c v m ≠ 0 ∧ r ∈ deletions m :=
    ⟨m,(mem_filter.mp hm).1,(mem_filter.mp hm).2,hr⟩
  obtain ⟨L,ne,hl⟩ := deletionRow a c v h r act
  refine ⟨L,ne,?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    obtain ⟨ht,nz⟩ := mem_filter.mp ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,e⟩ := mem_image.mp hd
    have mem := Multiset.mem_toFinset.mp hi
    obtain ⟨s,_,rfl⟩ := Multiset.mem_map.mp mem
    have eq : (x s).val ::ₘ r = bag x := by rw [← e,Multiset.cons_erase mem]
    exact mem_image.mpr ⟨x s,mem_filter.mpr ⟨mem_univ _,(hl _).mp (eq.symm ▸ nz)⟩,eq⟩
  · intro ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    have inside : addIndex r n ∈ bags j N := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
      obtain ⟨i,hi,e⟩ := mem_image.mp hr
      obtain ⟨s,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hi)
      exact mem_image.mpr ⟨Function.update x s n,mem_univ _,by rw [bagUpdate,e]; rfl⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨inside,(hl _).mpr (mem_filter.mp hn).2⟩,?_⟩
    exact mem_image.mpr ⟨n.val,by simp [addIndex],by simp [addIndex]⟩
end I4Dispersa
