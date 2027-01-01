import ArticleOne.I4ContactoAnglePerimeterBound
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

theorem interiorCost {ι : Type} {W t g : ℝ} {K : ℕ} (pK : 0 < K) (pW : 0 < W)
    (pt : 0 < t) (tw : t ≤ W) (pg : 0 < g) (hg : g < 1) (entropy : (2:ℝ)^(2-g)=3)
    (s : Finset ι) (a b l : ι → ℝ)
    (retained : ∀ i ∈ s, t ≤ l i)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Separate (fromXY (a i) (b i) (l i)) (fromXY (a j) (b j) (l j)))
    (inner : ∀ i ∈ s, 0 ≤ a i-l i ∧ a i ≤ W ∧ 0 ≤ b i-l i ∧ b i ≤ K*W) :
    let A := (area (complement 0 0 W (K*W) s a b l)).toReal
    (K:ℝ)^(1-g)*W^(2-g) ≤
      A*t^(-g) + 64*t^(1-g)*(6*(W+K*W)+24*A/t)/(1-(2:ℝ)^(-(1-g))) := by
  let D := (K:ℝ)*W
  have pD : 0 < D := by unfold D;positivity
  let F := complement 0 0 W D s a b l
  let T := {u // selected t F u}
  let U := fun u : T => gridTriangle t u.val
  let V := fun i : ↥s => fromXY (a i) (b i) (l i)
  let A := (area F).toReal
  let Z := polygonIndex s
  let E := polygonEdges 0 0 W D a b l
  have op := openComplement 0 0 W D s a b l
  have f := fill t pt F op
  have inf : area F ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono ?_).trans (rect 0 0 W D pW.le).le)
    exact fun _ h => ⟨Ioo_subset_Icc_self h.1.1,Ioo_subset_Icc_self h.1.2⟩
  have bd := polygonBorder (x:=0) (y:=0) s a b l pW pD (fun i hi => pt.trans_le (retained i hi))
  obtain ⟨sum,le⟩ := dyadicCost pt hg op inf Z E bd
  have sub : wx ⁻¹' F ⊆ rectWV 0 0 W D := by
    rw [rectCoordinate]
    exact fun _ h => ⟨Ioo_subset_Icc_self h.1.1,Ioo_subset_Icc_self h.1.2⟩
  have vSub (i : ↥s) : posSet (V i) ⊆ rectWV 0 0 W D := by
    unfold V
    rw [← trianglePreimage,rectCoordinate]
    intro z h
    have r := triangleBox (show wx z ∈ triXY (a i) (b i) (l i) from ⟨h.1.le,h.2.1.le,h.2.2.le⟩)
    have ⟨a,b,c,d⟩ := inner i i.property
    exact ⟨⟨a.trans r.1.1,r.1.2.trans (by simpa using b)⟩,⟨c.trans r.2.1,r.2.2.trans (by simpa using d)⟩⟩
  have dis (i : ↥s) : Disjoint (wx ⁻¹' F) (posSet (V i)) := by
    unfold V
    rw [← trianglePreimage]
    apply Set.disjoint_left.mpr
    intro z h v
    exact h.2 (Set.mem_iUnion₂.mpr ⟨i.val,i.property,v.1.le,v.2.1.le,v.2.2.le⟩)
  have noLines : ∀ᵐ z : ℝ × ℝ ∂area,
      ∀ i : ↥s, wx z ∈ triXY (a i) (b i) (l i) → wx z ∈ triInterior (a i) (b i) (l i) :=
    ae_all_iff.mpr fun i => wxQMP.ae (closedTriAE _ _ _)
  let P' : ↥s ⊕ T → Triangle := Sum.elim V U
  have ds : RectangleDissection P' U 0 0 W D := by
    refine ⟨?_,f.nl,?_,fun i => (f.nSub i).trans sub,?_,f.negativeDisjoint,?_,?_⟩
    · rintro (i|u)
      · exact pt.trans_le (retained i i.property)
      exact f.pl u
    · rintro (i|u)
      · exact vSub i
      exact (f.pSub u).trans sub
    · rintro (i|u) (j|v) ne
      · apply Set.disjoint_left.mpr
        intro z h k
        exact sep i i.property j j.property (fun e => ne (congrArg Sum.inl (Subtype.ext e))) _ _ h k
      · exact (dis i).symm.mono_right (f.pSub v)
      · exact (dis j).mono_left (f.pSub u)
      exact f.positiveDisjoint (fun e => ne (congrArg Sum.inr e))
    · rintro (i|u) v
      · exact (dis i).symm.mono_right (f.nSub v)
      exact f.cross u v
    have aeRect := wxQMP.ae (closedRectAE 0 0 W D)
    filter_upwards [aeRect,noLines,f.cover] with z h r fill hz
    have hrect := h ((Set.ext_iff.mp (rectCoordinate 0 0 W D) z).mp hz)
    by_cases q : z ∈ wx ⁻¹' F
    · rcases fill q with hp|hn
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
        exact Or.inl (Set.mem_iUnion.mpr ⟨Sum.inr i,hi⟩)
      exact Or.inr hn
    · have h : wx z ∈ ⋃ i ∈ s, triXY (a i) (b i) (l i) := Classical.byContradiction fun n => q ⟨hrect,n⟩
      obtain ⟨i,hi,bmem⟩ := Set.mem_iUnion₂.mp h
      refine Or.inl (Set.mem_iUnion.mpr ⟨Sum.inl ⟨i,hi⟩,?_⟩)
      change z ∈ posSet (fromXY (a i) (b i) (l i))
      rw [← trianglePreimage]
      exact r ⟨i,hi⟩ bmem
  have costs := rectangleCost pK pW pg hg entropy ds
    (Summable.sum _ (hasSum_fintype _).summable sum) sum
  have perimeter := perimeterInterior (x:=0) (y:=0) pt pW.le pD.le s s (subset_refl s) a b l retained sep (by simpa [D] using inner)
  simp only [Finset.sdiff_self,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] at perimeter
  have sl : ∑ i ∈ s, l i ≤ 4*A/t := (le_div_iff₀ pt).mpr (by dsimp [A,F];nlinarith)
  have count : (s.card:ℝ)*t ≤ ∑ i ∈ s, l i := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum retained
  apply costs.trans (le.trans ?_)
  unfold Z E
  rw [polygonSize,polygonLength _ _ _ _ pW.le pD.le (fun i hi => pt.le.trans (retained i hi))]
  apply add_le_add_right
  have q := rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (show -(1-g) < 0 by linarith)
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr q.le)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd : t ≤ D := tw.trans (le_mul_of_one_le_left pW.le (by exact_mod_cast pK))
  have sh : (∑ i ∈ s, l i) ≤ 4*A/t := sl
  have sc : t*(s.card:ℝ) ≤ 4*A/t := (by simpa [mul_comm] using count : t*(s.card:ℝ) ≤ ∑ i ∈ s,l i).trans sl
  change 2*(W+D)+3*(∑ i ∈ s,l i)+t*((↑(4+3*s.card):ℝ)) ≤ 6*(W+D)+24*A/t
  push_cast
  have e : t*(4+3*(s.card:ℝ))=4*t+3*(t*s.card) := by ring
  rw [e]
  have cap := add_le_add (mul_le_mul_of_nonneg_left sh (by norm_num : (0:ℝ) ≤ 3)) (mul_le_mul_of_nonneg_left sc (by norm_num : (0:ℝ) ≤ 3))
  have d0 : 0 ≤ D := pD.le
  have cap' : 3*(∑ i ∈ s,l i)+3*(t*s.card) ≤ 24*A/t := cap.trans_eq (by ring)
  linarith only [cap',tw,d0]
