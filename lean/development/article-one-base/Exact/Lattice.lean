import Exact.Targets

/-! A finite packing argument for the common angle scale. All triangles
here are sets of lattice points, with the three boundary lines included. -/
namespace ArticleI
open Finset
abbrev Cell := ℤ × ℤ
structure Tile where
  x : ℤ
  y : ℤ
  leg : ℕ
  deriving DecidableEq

def corner (t : Tile) (k : ℕ) : Finset Cell :=
  ((range k) ×ˢ (range k)).image (fun p => (t.x-p.1,t.y-p.2))

def tileCells (t : Tile) : Finset Cell :=
  (corner t t.leg).filter (fun z => t.x+t.y < z.1+z.2+t.leg)

theorem cornerMem (t : Tile) (k : ℕ) (z : Cell) :
    z ∈ corner t k ↔ z.1 ≤ t.x ∧ t.x < z.1+k ∧ z.2 ≤ t.y ∧ t.y < z.2+k := by
  rcases z with ⟨x,y⟩
  simp only [corner,mem_image,mem_product,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,b⟩,h,e⟩
    dsimp at *
    omega
  · intro h
    refine ⟨⟨(t.x-x).toNat,(t.y-y).toNat⟩,?_⟩
    dsimp
    omega

theorem tileMem (t : Tile) (z : Cell) :
    z ∈ tileCells t ↔ z.1 ≤ t.x ∧ z.2 ≤ t.y ∧ t.x+t.y < z.1+z.2+t.leg := by
  rw [tileCells,mem_filter,cornerMem]
  omega

theorem cornerCard (t : Tile) (k : ℕ) : (corner t k).card ≤ k*k := by
  exact card_image_le.trans (by simp)

def latticeStrip (k : ℕ) (t : Tile) : Finset Cell :=
  ((range k) ×ˢ (range (t.leg-2*k))).image
    (fun p => (t.x-k-p.2,t.y-t.leg+k+p.2-p.1))

theorem stripCount (k : ℕ) (t : Tile) :
    (latticeStrip k t).card = k * (t.leg-2*k) := by
  rw [latticeStrip,card_image_of_injective,card_product,card_range,card_range]
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  simp only [Prod.mk.injEq] at *
  omega

theorem stripIncidence {k : ℕ} {t : Tile} {z : Cell} (hz : z ∈ latticeStrip k t) :
    z ∈ corner t t.leg ∧ (z.1+k,z.2) ∈ tileCells t ∧ (z.1,z.2+k) ∈ tileCells t ∧
    (z.1+k,z.2+k) ∈ tileCells t ∧ z ∉ tileCells t := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
  simp only [mem_product,mem_range] at hab
  simp only [cornerMem,tileMem]
  omega

structure Packing (box : Finset Cell) (s : Finset Tile) : Prop where
  fits : ∀ t ∈ s, corner t t.leg ⊆ box
  apart : (s : Set Tile).PairwiseDisjoint tileCells
  size : ∀ t ∈ s, 4 ≤ t.leg

def holes (box : Finset Cell) (s : Finset Tile) := box \ s.biUnion tileCells

variable {box : Finset Cell} {s : Finset Tile}

theorem stripTotal (h : Packing box s) (k : ℕ) :
    ∑ t ∈ s, k*(t.leg-2*k) ≤ (holes box s).card + ∑ t ∈ s, min k t.leg * min k t.leg := by
  let caps := fun t : Tile => corner t (min k t.leg)
  have pair : (s : Set Tile).PairwiseDisjoint (latticeStrip k) := by
    intro t ht u hu ne
    apply disjoint_left.mpr
    intro z hz h'
    exact disjoint_left.mp (h.apart ht hu ne) (stripIncidence hz).2.2.2.1
      (stripIncidence h').2.2.2.1
  have sub : s.biUnion (latticeStrip k) ⊆ holes box s ∪ s.biUnion caps := by
    intro z hz
    obtain ⟨t,ht,zt⟩ := mem_biUnion.mp hz
    obtain ⟨cz,x,y,_,nz⟩ := stripIncidence zt
    by_cases u : z ∈ s.biUnion tileCells
    · obtain ⟨v,hv,zv⟩ := mem_biUnion.mp u
      have ne : t ≠ v := by rintro rfl; exact nz zv
      have nx := disjoint_left.mp (h.apart ht hv ne) x
      have ny := disjoint_left.mp (h.apart ht hv ne) y
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨v,hv,?_⟩
      simp only [caps,cornerMem,tileMem,Nat.cast_min] at nx ny zv ⊢
      omega
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h.fits _ ht cz,u⟩)
  have e := card_biUnion pair
  simp only [stripCount] at e
  rw [← e]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum (fun t _ => cornerCard t _))) _))
end ArticleI
