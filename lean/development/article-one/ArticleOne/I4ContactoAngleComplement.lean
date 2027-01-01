import ArticleOne.I4ContactoAnglePolygon
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def rectOpen (x y W D : ℝ) := Ioo x (x+W) ×ˢ Ioo y (y+D)

def rectangleEdges (x y W D : ℝ) (i : Fin 4) : Edge :=
  if i.val=0 then segmentEdge (x,y) (x,y+D)
  else if i.val=1 then segmentEdge (x+W,y) (x+W,y+D)
  else if i.val=2 then segmentEdge (x,y) (x+W,y)
  else segmentEdge (x,y+D) (x+W,y+D)

lemma rectOpenBorder {x y W D : ℝ} (pW : 0 < W) (pD : 0 < D) :
    frontier (rectOpen x y W D) ⊆ ⋃ i : Fin 4, (rectangleEdges x y W D i).point '' Icc (0:ℝ) 1 := by
  rintro ⟨a,b⟩ h
  have growX : x < x+W := by linarith
  have growY : y < y+D := by linarith
  rw [rectOpen,frontier_prod_eq,closure_Ioo growX.ne,closure_Ioo growY.ne,
    frontier_Ioo growX,frontier_Ioo growY] at h
  have witness (i : Fin 4) (u : ℝ) (z : u ∈ Icc (0:ℝ) 1)
      (e : (rectangleEdges x y W D i).point u = (a,b)) :
      (a,b) ∈ ⋃ i : Fin 4, (rectangleEdges x y W D i).point '' Icc (0:ℝ) 1 :=
    Set.mem_iUnion.mpr ⟨i,u,z,e⟩
  rcases h with ⟨⟨a₀,a₁⟩,hb⟩|⟨ha,⟨b₀,b₁⟩⟩
  · have u : (a-x)/W ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith) pW.le,(div_le_iff₀ pW).mpr (by linarith)⟩
    have hb' : b=y ∨ b=y+D := by simpa using hb
    rcases hb' with rfl|e
    · apply witness 2 _ u
      simp [rectangleEdges,segmentEdge]
      field_simp
      ring
    subst b
    apply witness 3 _ u
    simp [rectangleEdges,segmentEdge]
    field_simp
    ring
  have u : (b-y)/D ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) pD.le,(div_le_iff₀ pD).mpr (by linarith)⟩
  have ha' : a=x ∨ a=x+W := by simpa using ha
  rcases ha' with rfl|e
  · apply witness 0 _ u
    simp [rectangleEdges,segmentEdge]
    field_simp
    ring
  subst a
  apply witness 1 _ u
  simp [rectangleEdges,segmentEdge]
  field_simp
  ring

lemma frontierFinite {ι α : Type} [TopologicalSpace α] (S : Finset ι) (V : ι → Set α) :
    frontier (⋃ i ∈ S, V i) ⊆ ⋃ i ∈ S, frontier (V i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert,Finset.set_biUnion_insert]
    exact (frontier_union_subset _ _).trans (union_subset
      (inter_subset_left.trans subset_union_left) ((inter_subset_right.trans ih).trans subset_union_right))

def complement {ι : Type} (x y W D : ℝ) (S : Finset ι) (a b l : ι → ℝ) :=
  rectOpen x y W D \ ⋃ i ∈ S, triXY (a i) (b i) (l i)

def polygonEdges {ι : Type} (x y W D : ℝ) (a b l : ι → ℝ) : Fin 4 ⊕ (ι × Fin 3) → Edge
  | .inl i => rectangleEdges x y W D i
  | .inr (i,j) => triEdges (a i) (b i) (l i) j

def polygonIndex {ι : Type} (S : Finset ι) : Finset (Fin 4 ⊕ (ι × Fin 3)) :=
  Finset.univ.disjSum (S ×ˢ Finset.univ)

lemma openComplement {ι : Type} (x y W D : ℝ) (S : Finset ι) (a b l : ι → ℝ) :
    IsOpen (complement x y W D S a b l) :=
  (isOpen_Ioo.prod isOpen_Ioo).sdiff (isClosed_biUnion_finset fun _ _ => closedTri _ _ _)

theorem polygonBorder {ι : Type} {x y W D : ℝ} (S : Finset ι) (a b l : ι → ℝ)
    (pW : 0 < W) (pD : 0 < D) (pos : ∀ i ∈ S, 0 < l i) :
    frontier (complement x y W D S a b l) ⊆
      ⋃ i ∈ polygonIndex S, (polygonEdges x y W D a b l i).point '' Icc (0:ℝ) 1 := by
  intro z h
  change z ∈ frontier (rectOpen x y W D ∩ (⋃ i ∈ S, triXY (a i) (b i) (l i))ᶜ) at h
  rcases frontier_inter_subset _ _ h with r|s
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (rectOpenBorder pW pD r.1)
    exact Set.mem_iUnion₂.mpr ⟨Sum.inl i,Finset.inl_mem_disjSum.mpr (mem_univ _),hi⟩
  have f := s.2
  rw [frontier_compl] at f
  obtain ⟨i,hi,k⟩ := Set.mem_iUnion₂.mp (frontierFinite S _ f)
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (triangleBorder (pos i hi) k)
  exact Set.mem_iUnion₂.mpr ⟨Sum.inr (i,j),Finset.inr_mem_disjSum.mpr (mem_product.mpr ⟨hi,mem_univ _⟩),hj⟩

lemma triEdgesLength (a b l : ℝ) (p : 0 ≤ l) (i : Fin 3) :
    (triEdges a b l i).length = l := by
  fin_cases i <;> simp [triEdges,segmentEdge,Prod.dist_eq,Real.dist_eq,abs_of_nonneg p,abs_of_nonpos (neg_nonpos.mpr p),
    max_eq_left p,max_eq_right p]

lemma polygonSize {ι : Type} (S : Finset ι) :
    (polygonIndex S).card = 4+3*S.card := by
  simp [polygonIndex,card_disjSum,card_product,mul_comm]

lemma polygonLength {ι : Type} {x y W D : ℝ} (S : Finset ι) (a b l : ι → ℝ)
    (pW : 0 ≤ W) (pD : 0 ≤ D) (pl : ∀ i ∈ S, 0 ≤ l i) :
    ∑ i ∈ polygonIndex S, (polygonEdges x y W D a b l i).length =
      2*(W+D)+3*∑ i ∈ S, l i := by
  rw [polygonIndex,Finset.sum_disjSum,Finset.sum_product]
  have e : ∑ i : Fin 4, (rectangleEdges x y W D i).length = 2*(W+D) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    simp [rectangleEdges,segmentEdge,Prod.dist_eq,Real.dist_eq,abs_of_nonneg pW,abs_of_nonneg pD,
      abs_of_nonpos (neg_nonpos.mpr pW),abs_of_nonpos (neg_nonpos.mpr pD),max_eq_left pW,max_eq_right pW,
      max_eq_left pD,max_eq_right pD]
    ring
  have h : (∑ i ∈ S, ∑ j : Fin 3, (triEdges (a i) (b i) (l i) j).length) = 3*∑ i ∈ S, l i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [triEdgesLength _ _ _ (pl i hi),nsmul_eq_mul]
  exact congrArg₂ (·+·) e h
