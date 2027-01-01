import ArticleOne.I4DispersaIncidence
noncomputable section
namespace I4Dispersa
open Finset
open scoped Classical
variable {k ι : Type} [Field k] {j N : ℕ}

theorem majority (a : Finset (Fin j → ι)) (c : (Fin j → ι) → k)
    (v : Fin N → ι → k) (h : (j.factorial : k) ≠ 0)
    (span : ∀ L : (ι → k) →ₗ[k] k, L ≠ 0 → ∃ n, L (v n) ≠ 0)
    (V : Fin j → ι → k) (nz : form a c V ≠ 0)
    (ok : Multiset ℕ → Prop) (bad : Multiset ℕ → Fin N → Prop)
    (w b : ℕ) (margin : 2*w*j < b)
    (cover : ∀ m ∈ kept a c v, ¬ ok m → ∃ n : Fin N, n.val ∈ m ∧ bad (m.erase n.val) n)
    (ratio : ∀ r ∈ (kept a c v).biUnion deletions, ∀ L : (ι → k) →ₗ[k] k, L ≠ 0 →
      b * (univ.filter fun n => L (v n) ≠ 0 ∧ bad r n).card ≤
        w * (univ.filter fun n => L (v n) ≠ 0).card) :
    ((kept a c v).filter fun m => ¬ ok m).card < ((kept a c v).filter ok).card := by
  let T := kept a c v
  let rows := T.biUnion deletions
  let all (r) := T.filter fun m => r ∈ deletions m
  let B (r) := (univ.filter fun n : Fin N => addIndex r n ∈ T ∧ bad r n).image (addIndex r)
  have size (m) (hm : m ∈ T) : Multiset.card m = j := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
    simp [bag]
  have total : (T.filter ok).card + (T.filter fun m => ¬ ok m).card = T.card :=
    card_filter_add_card_filter_not ..
  apply reinsert _ _ rows all B j w b _ _ _ _ margin
  · intro m hm
    obtain ⟨mt,mo⟩ := mem_filter.mp hm
    obtain ⟨n,hn,bn⟩ := cover m mt mo
    have e : addIndex (m.erase n.val) n = m := Multiset.cons_erase hn
    exact mem_biUnion.mpr ⟨_,mem_biUnion.mpr ⟨m,mt,mem_image.mpr
      ⟨n.val,Multiset.mem_toFinset.mpr hn,rfl⟩⟩,mem_image.mpr
        ⟨n,mem_filter.mpr ⟨mem_univ _,by rw [e]; exact mt,bn⟩,e⟩⟩
  · intro r hr
    obtain ⟨L,ne,eq⟩ := actualRow a c v h r hr
    have inj : Function.Injective (addIndex r : Fin N → Multiset ℕ) := by
      intro x y he
      simp [addIndex] at he
      exact Fin.ext he
    change b * (B r).card ≤ w * (all r).card
    unfold B all T
    rw [eq,card_image_of_injective _ inj,card_image_of_injective _ inj]
    apply le_trans _ (ratio r hr L ne)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro n hn
    obtain ⟨hu,mt,bn⟩ := mem_filter.mp hn
    have del : r ∈ deletions (addIndex r n) :=
      mem_image.mpr ⟨n.val,by simp [addIndex],by simp [addIndex]⟩
    have hm : addIndex r n ∈ ((kept a c v).filter fun m => r ∈ deletions m) := mem_filter.mpr ⟨mt,del⟩
    rw [eq] at hm
    obtain ⟨y,hy,e⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨hu,inj e ▸ (mem_filter.mp hy).2,bn⟩
  · rw [total]
    exact deletionCount T rows size
  · rw [total]
    obtain ⟨x,hx⟩ := hit a c v h span V nz
    exact card_pos.mpr ⟨bag x,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hx⟩⟩
end I4Dispersa
