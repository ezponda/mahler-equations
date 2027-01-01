import ArticleOne.I4Dispersa
noncomputable section
namespace I4Dispersa
open Finset
variable {ι ρ k : Type} [DecidableEq ι] [Field k]

theorem survives (G B : Finset ι) (e : ι → ℕ) (c : ι → k) (N : ℕ)
    (lt : B.card < G.card) (inj : Set.InjOn e G)
    (small : ∀ i ∈ G, e i ≤ N) (nz : ∀ i ∈ G, c i ≠ 0) :
    ∃ n ≤ N, (∑ i ∈ G ∪ B, if e i = n then c i else 0) ≠ 0 := by
  have h : ¬ G.image e ⊆ B.image e := by
    intro sub
    have le := (card_le_card sub).trans card_image_le
    rw [card_image_of_injOn inj] at le
    exact lt.not_ge le
  obtain ⟨n,hn,nb⟩ := Set.not_subset.mp h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  refine ⟨_,small i hi,?_⟩
  rw [sum_eq_single_of_mem i (mem_union_left _ hi), if_pos rfl]
  · exact nz i hi
  · intro j hj ne
    apply if_neg
    intro eq
    rcases mem_union.mp hj with hg | hb
    · exact ne (inj hg hi eq)
    · exact nb (mem_image.mpr ⟨j,hb,eq⟩)

theorem reinsert (G B : Finset ι) (rows : Finset ρ) (all bad : ρ → Finset ι)
    (j a b : ℕ) (cover : B ⊆ rows.biUnion bad)
    (ratio : ∀ r ∈ rows, b * (bad r).card ≤ a * (all r).card)
    (mult : (∑ r ∈ rows, (all r).card) ≤ j * (G.card + B.card))
    (pos : 0 < G.card + B.card) (margin : 2 * a * j < b) :
    B.card < G.card := by
  have le : b * B.card ≤ a * (j * (G.card + B.card)) := by
    calc
      _ ≤ b * ∑ r ∈ rows, (bad r).card :=
        Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
      _ ≤ a * ∑ r ∈ rows, (all r).card := by
        rw [mul_sum, mul_sum]
        exact sum_le_sum ratio
      _ ≤ _ := Nat.mul_le_mul_left _ mult
  by_contra! contra
  have hp : 0 < B.card := by omega
  have step := Nat.mul_le_mul_left (a*j) (show G.card+B.card ≤ 2*B.card by omega)
  nlinarith [Nat.mul_lt_mul_of_pos_right margin hp]

end I4Dispersa
