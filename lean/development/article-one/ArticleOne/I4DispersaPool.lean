import ArticleOne.I4DispersaMajority
noncomputable section
namespace I4Dispersa
open Finset
open scoped Classical
variable {k ι : Type} [Field k] {N : ℕ}
abbrev Label := ℕ × ℕ
structure Data (ι k : Type) (l : Label) where
  a : Finset (Fin l.2 → ι)
  c : (Fin l.2 → ι) → k

def block (v : Fin N → ι → k) (D : ∀ l, Data ι k l) (l : Label) :=
  (kept (D l).a (D l).c v).image (fun m => (l.1,m))
def key (x : Contribution) : Label := (x.1,x.2.card)
def mass (v : Fin N → ι → k) (D : ∀ l, Data ι k l) (x : Contribution) :=
  W (D (key x)).a (D (key x)).c v x.2

theorem key_block (v : Fin N → ι → k) (D : ∀ l, Data ι k l) (l : Label)
    (x : Contribution) (hx : x ∈ block v D l) :
    key x = l ∧ mass v D x ≠ 0 := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨hm,hz⟩ := mem_filter.mp hm
  obtain ⟨y,_,rfl⟩ := mem_image.mp hm
  have e : key (l.1,bag y) = l := by simp [key,bag]
  exact ⟨e,by unfold mass; rw [e]; exact hz⟩

theorem disjointBlocks (v : Fin N → ι → k) (D : ∀ l, Data ι k l) (S : Finset Label) :
    (S : Set Label).PairwiseDisjoint (block v D) := by
  intro l _ t _ ne
  exact disjoint_left.mpr fun x hx hy => ne
    ((key_block v D l x hx).1.symm.trans (key_block v D t x hy).1)

def pool (v : Fin N → ι → k) (D : ∀ l, Data ι k l) (S : Finset Label) :=
  ∑ l ∈ S, piece l.1 (D l).a (D l).c v

theorem poolCoeff (v : Fin N → ι → k) (D : ∀ l, Data ι k l) (S : Finset Label)
    (h : ∀ l ∈ S, (l.2.factorial : k) ≠ 0) (n : ℕ) :
    (pool v D S).coeff n = ∑ x ∈ S.biUnion (block v D),
      if exponent x = n then mass v D x else 0 := by
  rw [pool,Polynomial.finsetSum_coeff,sum_biUnion (disjointBlocks v D S)]
  apply sum_congr rfl
  intro l hl
  rw [pieceCoeff _ _ _ _ (h l hl),block,sum_image (by
    intro x _ y _ e; exact (Prod.mk.inj e).2)]
  apply sum_congr rfl
  intro m hm
  have e := (key_block v D l (l.1,m) (mem_image.mpr ⟨m,hm,rfl⟩)).1
  unfold mass
  rw [e]

theorem poolMajority (v : Fin N → ι → k) (D : ∀ l, Data ι k l) (S : Finset Label)
    (hs : S.Nonempty) (ok : Contribution → Prop)
    (each : ∀ l ∈ S, ((kept (D l).a (D l).c v).filter fun m => ¬ ok (l.1,m)).card <
      ((kept (D l).a (D l).c v).filter fun m => ok (l.1,m)).card) :
    ((S.biUnion (block v D)).filter fun x => ¬ ok x).card <
      ((S.biUnion (block v D)).filter ok).card := by
  have count (p : Contribution → Prop) [DecidablePred p] :
      ((S.biUnion (block v D)).filter p).card =
      ∑ l ∈ S, ((kept (D l).a (D l).c v).filter fun m => p (l.1,m)).card := by
    have cnt {α : Type} (s : Finset α) (q : α → Prop) [DecidablePred q] :
        (s.filter q).card = ∑ i ∈ s, if q i then (1 : ℕ) else 0 := by rw [← sum_filter]; simp
    rw [cnt,sum_biUnion (disjointBlocks v D S)]
    apply sum_congr rfl
    intro l _
    rw [block,sum_image (by intro x _ y _ e; exact (Prod.mk.inj e).2),cnt]
  rw [count (fun x => ¬ ok x),count ok]
  exact sum_lt_sum_of_nonempty hs each
end I4Dispersa
