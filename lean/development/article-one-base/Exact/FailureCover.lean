import Exact.Obstruction

/-! Merge all failures with one rational label into one tile. The
rectangle is larger than the tested region at the bottom and left. -/
noncomputable section
namespace ArticleI
open Finset
open scoped Classical
variable {p q M B W D : ℕ}

def BadTag (p q M B : ℕ) (z : Cell) (c : ℚ) :=
  Nonempty (Obstruction p q M B z.1.toNat z.2.toNat (z.1.toNat+z.2.toNat) 3 36 c)

def Tagged (p q M B : ℕ) (t : Tile) (c : ℚ) :=
  ∀ z ∈ tileCells t, Nonempty
    (Obstruction p q M B z.1.toNat z.2.toNat (z.1.toNat+z.2.toNat) 9 27 c)

theorem oneTile (hm : 2 ≤ M) (hb : M^36 ≤ B) {s : Finset Cell}
    (hs : s.Nonempty) (fit : s ⊆ board W D)
    (test : ∀ z ∈ s, core W D z.1.toNat z.2.toNat)
    {c : ℚ} (tag : ∀ z ∈ s, BadTag p q M B z c) :
    ∃ t : Tile, 4 ≤ t.leg ∧ t.leg ≤ W ∧ corner t t.leg ⊆ board W D ∧
      s ⊆ tileCells t ∧ Tagged p q M B t c := by
  obtain ⟨l,hl,lmax⟩ := exists_max_image s (fun z => z.1.toNat) hs
  obtain ⟨r,hr,rmax⟩ := exists_max_image s (fun z => z.2.toNat) hs
  obtain ⟨u,hu,low⟩ := exists_min_image s (fun z => z.1.toNat+z.2.toNat) hs
  obtain ⟨a⟩ := mergeFailure (Classical.choice (tag l hl)) (Classical.choice (tag r hr))
    (Classical.choice (tag u hu))
  have edge : r.2.toNat+3 < u.1.toNat+u.2.toNat := by
    by_contra! h
    obtain ⟨b⟩ := relaxFailure hm a (Nat.zero_le _) le_rfl (by simpa using h)
    exact noLeftEdge hm hb b
  let t : Tile := ⟨l.1,r.2,l.1.toNat+r.2.toNat+4-(u.1.toNat+u.2.toNat)⟩
  have lu := lmax _ hu
  have ru := rmax _ hu
  have lc := test _ hl
  have rc := test _ hr
  simp only [core] at lc rc
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · dsimp [t]; omega
  · dsimp [t]; omega
  · intro z hz
    simp only [cornerMem,board,mem_product,mem_Icc,t] at hz ⊢
    omega
  · intro z hz
    have e := fit hz
    simp only [board,mem_product,mem_Icc] at e
    have g := lmax z hz
    have f := rmax z hz
    have k := low z hz
    rw [tileMem]
    dsimp [t]
    omega
  · intro z hz
    rw [tileMem] at hz
    dsimp [t] at hz
    exact relaxFailure hm a (by omega) (by omega) (by omega)

theorem tileCover (hm : 2 ≤ M) (hb : M^36 ≤ B) (cop : p.Coprime q)
    {bad : Finset Cell} (fit : bad ⊆ board W D)
    (test : ∀ z ∈ bad, core W D z.1.toNat z.2.toNat)
    (tags : ∀ z ∈ bad, ∃ c : ℚ, BadTag p q M B z c) :
    ∃ s : Finset Tile, Packing (board W D) s ∧ (∀ t ∈ s, t.leg ≤ W) ∧
      bad ⊆ s.biUnion tileCells := by
  have f (z : Cell) : ∃ c, z ∈ bad → BadTag p q M B z c := by
    by_cases hz : z ∈ bad
    · obtain ⟨c,h⟩ := tags _ hz
      exact ⟨c,fun _ => h⟩
    exact ⟨0,fun h => (hz h).elim⟩
  choose label good using f
  let C := bad.image label
  let fiber := fun c => bad.filter (fun z => label z = c)
  have pick (c : ↥C) : ∃ t : Tile, 4 ≤ t.leg ∧ t.leg ≤ W ∧ corner t t.leg ⊆ board W D ∧
      fiber c.val ⊆ tileCells t ∧ Tagged p q M B t c.val := by
    apply oneTile hm hb
    · obtain ⟨z,hz,e⟩ := mem_image.mp c.property
      exact ⟨z,mem_filter.mpr ⟨hz,e⟩⟩
    · exact (filter_subset _ _).trans fit
    · exact fun z hz => test z (mem_filter.mp hz).1
    · intro z hz
      obtain ⟨h,e⟩ := mem_filter.mp hz
      rw [← e]
      exact good z h
  choose T ht using pick
  let s := univ.image T
  have pre (t) (e : t ∈ s) : ∃ c, T c = t := by
    simpa [s] using e
  refine ⟨s,⟨?_,?_,?_⟩,?_,?_⟩
  · intro t h
    obtain ⟨c,rfl⟩ := pre t h
    exact (ht c).2.2.1
  · intro t h u k ne
    obtain ⟨c,rfl⟩ := pre _ h
    obtain ⟨d,rfl⟩ := pre _ k
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨g⟩ := (ht c).2.2.2.2 z hz
    obtain ⟨a⟩ := (ht d).2.2.2.2 z hw
    exact ne (congrArg T (Subtype.ext (labelDisjoint hm cop g a)))
  · intro t h
    obtain ⟨c,rfl⟩ := pre _ h
    exact (ht c).1
  · intro t h
    obtain ⟨c,rfl⟩ := pre _ h
    exact (ht c).2.1
  · intro z hz
    let c : ↥C := ⟨label z,mem_image_of_mem _ hz⟩
    exact mem_biUnion.mpr ⟨T c,mem_image_of_mem _ (mem_univ c),
      (ht c).2.2.2.1 (mem_filter.mpr ⟨hz,rfl⟩)⟩

theorem selectGood (hm : 2 ≤ M) (hb : M^36 ≤ B) (cop : p.Coprime q)
    {n step count : ℕ} (width : W = gridWidth n)
    (height : W*W ≤ D) (hs : 0 < step) (many : 17*(9+3*step*count) < 4*2^n)
    (good : ℕ → ℕ → Prop) (fail : ∀ x y, core W D x y → ¬ good x y →
      ∃ c, Nonempty (Obstruction p q M B x y (x+y) 3 36 c)) :
    ∃ (l : ℕ) (X : Finset ℕ), l ≤ W+D ∧ count ≤ X.card ∧
      (∀ x ∈ X, x ≤ l ∧ core W D x (l-x) ∧ good x (l-x)) ∧
      ∀ x ∈ X, ∀ y ∈ X, x < y → x+step ≤ y := by
  let bad := (board W D).filter (fun z => core W D z.1.toNat z.2.toNat ∧ ¬good z.1.toNat z.2.toNat)
  have tests (z) (hz : z ∈ bad) := (mem_filter.mp hz).2
  obtain ⟨s,pack,bound,cov⟩ := tileCover hm hb cop (bad:=bad) (filter_subset _ _)
    (fun z hz => (tests z hz).1) (fun z hz => fail _ _ (tests z hz).1 (tests z hz).2)
  obtain ⟨l,X,le,num,ok,apart⟩ := chooseBand width height pack bound hs many
  refine ⟨l,X,le,num,?_,apart⟩
  intro x hx
  obtain ⟨u,b,g⟩ := ok x hx
  refine ⟨u,b,?_⟩
  by_contra ng
  obtain ⟨i,o⟩ := mem_sdiff.mp g
  exact o (cov (mem_filter.mpr ⟨i,by simpa using And.intro b ng⟩))
end ArticleI
