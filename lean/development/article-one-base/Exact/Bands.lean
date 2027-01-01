import Exact.Packing

/-! A sum coordinate and a residue class give the common scale and
the separation of the selected abscissae. -/
noncomputable section
namespace ArticleI
open Finset
def board (W D : ℕ) : Finset Cell := Icc 1 (W:ℤ) ×ˢ Icc 1 (D:ℤ)

theorem boardSize (W D : ℕ) : (board W D).card = W*D := by
  simp [board,Int.card_Icc]

def core (W D x y : ℕ) : Prop := 8 ≤ x ∧ x ≤ W ∧ W ≤ y ∧ y ≤ D

def interiorHoles (s : Finset Tile) (W D : ℕ) :=
  holes (board W D) s \ (board 8 D ∪ board W W)

theorem freeLower {s : Finset Tile} {n W D : ℕ} (width : W = gridWidth n)
    (height : W*W ≤ D) (h : Packing (board W D) s) (bound : ∀ t ∈ s, t.leg ≤ W) :
    4*2^n*D ≤ 17*((interiorHoles s W D).card + 9*D) := by
  have a := latticePacking h n (width ▸ bound)
  rw [boardSize,width,gridWidth] at a
  change _ ≤ 17 * _ * (holes (board (gridWidth n) D) s).card at a
  rw [← width] at a
  have b : 4*2^n*D ≤ 17*(holes (board W D) s).card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(32*n))
    convert a using 1 <;> ring
  apply b.trans
  apply Nat.mul_le_mul_left
  have u := card_union_le (board 8 D) (board W W)
  rw [boardSize,boardSize] at u
  have sub : holes (board W D) s ⊆ interiorHoles s W D ∪ (board 8 D ∪ board W W) := by
    intro z hz
    by_cases hz' : z ∈ board 8 D ∪ board W W
    · exact mem_union_right _ hz'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,hz'⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem interiorBounds {s : Finset Tile} {W D : ℕ} {z : Cell}
    (h : z ∈ interiorHoles s W D) :
    0 < z.1 ∧ 0 < z.2 ∧ core W D z.1.toNat z.2.toNat := by
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  have e := (mem_sdiff.mp u).1
  simp only [board,mem_product,mem_Icc,mem_union] at e v
  unfold core
  omega

theorem chooseBand {s : Finset Tile} {n W D step count : ℕ}
    (width : W = gridWidth n) (height : W*W ≤ D) (h : Packing (board W D) s)
    (bound : ∀ t ∈ s, t.leg ≤ W) (hs : 0 < step)
    (many : 17*(9+3*step*count) < 4*2^n) :
    ∃ (l : ℕ) (X : Finset ℕ), l ≤ W+D ∧ count ≤ X.card ∧
      (∀ x ∈ X, x ≤ l ∧ core W D x (l-x) ∧ ((x:ℤ),((l-x:ℕ):ℤ)) ∈ holes (board W D) s) ∧
      ∀ x ∈ X, ∀ y ∈ X, x < y → x+step ≤ y := by
  have wp : 0 < W := by rw [width,gridWidth]; positivity
  have wd := (Nat.le_mul_of_pos_right W wp).trans height
  let src := interiorHoles s W D
  let label := fun z : Cell => (z.1.toNat+z.2.toNat,z.1.toNat % step)
  let dst := range (W+D+1) ×ˢ range step
  have lab (z) (hz : z ∈ src) : label z ∈ dst := by
    obtain ⟨_,_,_,hx,_,hy⟩ := interiorBounds hz
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [label];omega),
      mem_range.mpr (Nat.mod_lt _ hs)⟩
  have hit : ∃ t ∈ dst, count ≤ (src.filter fun z => label z = t).card := by
    by_contra! no
    have low := freeLower width height h bound
    have up := card_le_mul_card_image_of_maps_to lab count (fun t ht => (no t ht).le)
    simp only [dst,card_product,card_range] at up
    have sm : count*((W+D+1)*step) ≤ 3*step*count*D := by
      have g := Nat.mul_le_mul_left count (Nat.mul_le_mul_right step
        (show W+D+1 ≤ 3*D by omega))
      exact g.trans_eq (by ring)
    have big := Nat.mul_lt_mul_of_pos_right many (by omega : 0 < D)
    rw [mul_assoc,add_mul,mul_assoc 4] at big
    change 4*2^n*D ≤ 17*(src.card+9*D) at low
    rw [mul_assoc 4] at low
    omega
  obtain ⟨⟨l,r⟩,ht,hc⟩ := hit
  let F := src.filter fun z => label z = (l,r)
  let X := F.image fun z => z.1.toNat
  have pair (x : ℕ) (hx : x ∈ X) :
      x ≤ l ∧ core W D x (l-x) ∧ ((x:ℤ),((l-x:ℕ):ℤ)) ∈ holes (board W D) s ∧ x%step = r := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_filter.mp hz
    obtain ⟨px,py,g⟩ := interiorBounds u
    simp only [label,Prod.mk.injEq] at v
    have e : l-z.1.toNat = z.2.toNat := by omega
    rw [e,Int.toNat_of_nonneg px.le,Int.toNat_of_nonneg py.le,Prod.mk.eta]
    exact ⟨by omega,g,(mem_sdiff.mp u).1,v.2⟩
  refine ⟨l,X,?_,?_,fun x hx => ⟨(pair x hx).1,(pair x hx).2.1,(pair x hx).2.2.1⟩,?_⟩
  · simp [dst] at ht
    omega
  · apply hc.trans
    apply le_of_eq
    symm
    apply card_image_iff.mpr
    intro a ha b hb e
    obtain ⟨ua,va⟩ := mem_filter.mp ha
    obtain ⟨ub,vb⟩ := mem_filter.mp hb
    obtain ⟨pa,qa,_⟩ := interiorBounds ua
    obtain ⟨pb,qb,_⟩ := interiorBounds ub
    simp only [label,Prod.mk.injEq] at va vb
    dsimp at e
    exact Prod.ext (by omega) (by omega)
  · intro x hx y hy lt
    have g : y ≡ x [MOD step] := (pair y hy).2.2.2.trans (pair x hx).2.2.2.symm
    exact le_of_not_gt (fun h => (not_le_of_gt lt) (g.le_of_lt_add h))
end ArticleI
