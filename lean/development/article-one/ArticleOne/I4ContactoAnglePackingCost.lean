import ArticleOne.I4ContactoAnglePatchRectCost
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def clippedPiece (a b l x y : ℝ) :=
  wx ⁻¹' (triXY a b l ∩ {z | x ≤ z.1} ∩ {z | y ≤ z.2})

def cutCharge (g a b l x y : ℝ) :=
  thinConstant g*l*(max x (a-l)-(a-l))^(1-g) +
    if y ≤ b-l then 0 else thinConstant g*l*l^(1-g)

theorem packingCost {ι : Type} {x y W t g : ℝ} {K : ℕ} (pK : 0 < K) (pW : 0 < W)
    (pt : 0 < t) (tw : t ≤ W) (pg : 0 < g) (hg : g < 1) (entropy : (2:ℝ)^(2-g)=3)
    (s u : Finset ι) (sub : s ⊆ u) (a b l : ι → ℝ)
    (retained : ∀ i ∈ u, t ≤ l i)
    (bounds : ∀ i ∈ u, x ≤ a i ∧ a i ≤ x+W ∧ y ≤ b i ∧ b i ≤ y+K*W)
    (dis : (u : Set ι).PairwiseDisjoint fun i => triXY (a i) (b i) (l i))
    (inner : ∀ i ∈ s, x ≤ a i-l i ∧ a i ≤ x+W ∧ y ≤ b i-l i ∧ b i ≤ y+K*W)
    {C L : ℝ} (count : ((u \ s).card:ℝ)*t ≤ C) (legs : ∑ i ∈ u \ s, l i ≤ L) :
    let D := (K:ℝ)*W
    let A := (area (complement x y W D u a b l)).toReal
    (K:ℝ)^(1-g)*W^(2-g) ≤
      A*t^(-g) + 384*t^(1-g)*(W+D+4*A/t+C/2+L)/(1-(2:ℝ)^(-(1-g))) +
      ∑ i ∈ u, cutCharge g (a i) (b i) (l i) x y := by
  let D := (K:ℝ)*W
  have pD : 0 < D := by unfold D;positivity
  let F := complement x y W D u a b l
  let A := (area F).toReal
  let V := fun i => clippedPiece (a i) (b i) (l i) x y
  let cap := A*t^(-g) + 384*t^(1-g)*(W+D+4*A/t+C/2+L)/(1-(2:ℝ)^(-(1-g)))
  let z := fun i => cutCharge g (a i) (b i) (l i) x y
  have sep (i) (hi : i ∈ s) (j) (hj : j ∈ u) (ne : i ≠ j) :
      Separate (fromXY (a i) (b i) (l i)) (fromXY (a j) (b j) (l j)) := by
    intro w v r t
    have e : (w,v) ∈ posSet (fromXY (a i) (b i) (l i)) := r
    have f : (w,v) ∈ posSet (fromXY (a j) (b j) (l j)) := t
    rw [← trianglePreimage] at e f
    exact Set.disjoint_left.mp (dis (sub hi) hj ne) ⟨e.1.le,e.2.1.le,e.2.2.le⟩
      ⟨f.1.le,f.2.1.le,f.2.2.le⟩
  obtain ⟨fill,sm,le⟩ := complementCost pW pD pt tw hg s u sub a b l retained sep inner count legs
  have patchF : Patch g (wx ⁻¹' F) cap :=
    ⟨_,_,inferInstance,inferInstance,_,_,fill.pl,fill.nl,fill.pSub,fill.nSub,
      fill.positiveDisjoint,fill.negativeDisjoint,fill.cross,fill.cover,sm,sm,le⟩
  have patchesV : Patch g (⋃ i ∈ u, V i) (∑ i ∈ u, z i) := by
    apply patches
    · exact fun i hi => bothCutsPatch (pt.le.trans (retained i hi))
        (bounds i hi).1 (bounds i hi).2.2.1 hg
    intro i hi j hj ne
    exact Set.disjoint_left.mpr fun w h k =>
      Set.disjoint_left.mp (dis hi hj ne) h.1.1 k.1.1
  have d : Disjoint (wx ⁻¹' F) (⋃ i ∈ u, V i) := by
    apply Set.disjoint_left.mpr
    intro w h k
    obtain ⟨i,hi,t⟩ := Set.mem_iUnion₂.mp k
    exact h.2 (Set.mem_iUnion₂.mpr ⟨i,hi,t.1.1⟩)
  have both := patchUnion patchF patchesV (d.mono interior_subset interior_subset)
  have subR : (wx ⁻¹' F ∪ ⋃ i ∈ u, V i) ⊆ rectWV x y W D := by
    rw [rectCoordinate]
    intro w hw
    rcases hw with e|e
    · exact ⟨Ioo_subset_Icc_self e.1.1,Ioo_subset_Icc_self e.1.2⟩
    obtain ⟨i,hi,t⟩ := Set.mem_iUnion₂.mp e
    exact ⟨⟨t.1.2,t.1.1.1.trans (bounds i hi).2.1⟩,⟨t.2,t.1.1.2.1.trans (bounds i hi).2.2.2⟩⟩
  have cv : rectWV x y W D ≤ᵐ[area] (wx ⁻¹' F ∪ ⋃ i ∈ u, V i) := by
    rw [rectCoordinate]
    filter_upwards [wxQMP.ae (closedRectAE x y W D)] with w h hw
    by_cases v : wx w ∈ ⋃ i ∈ u, triXY (a i) (b i) (l i)
    · obtain ⟨i,hi,e⟩ := Set.mem_iUnion₂.mp v
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi,⟨e,hw.1.1⟩,hw.2.1⟩)
    exact Or.inl ⟨h hw,v⟩
  exact rectanglePatchCost pK pW pg hg entropy (patchMono both subR cv)
