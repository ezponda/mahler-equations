import ArticleOne.I4ContactoAngleFill
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def segmentEdge (a b : ℝ × ℝ) : Edge where
  point := fun t => (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2))
  length := dist a b
  nonneg := dist_nonneg
  lip := by
    intro x _ y _
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
    dsimp
    rw [show a.1+x*(b.1-a.1)-(a.1+y*(b.1-a.1))=(x-y)*(b.1-a.1) by ring,
      show a.2+x*(b.2-a.2)-(a.2+y*(b.2-a.2))=(x-y)*(b.2-a.2) by ring,
      abs_mul,abs_mul,abs_sub_comm b.1 a.1,abs_sub_comm b.2 a.2,mul_comm |x-y|,mul_comm |x-y|]
    exact max_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

def triXY (a b l : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ≤ a ∧ z.2 ≤ b ∧ a+b-l ≤ z.1+z.2}

def triInterior (a b l : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 < a ∧ z.2 < b ∧ a+b-l < z.1+z.2}

lemma closedTri (a b l : ℝ) : IsClosed (triXY a b l) :=
  (isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le continuous_const (continuous_fst.add continuous_snd)))

lemma openTri (a b l : ℝ) : IsOpen (triInterior a b l) :=
  (isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))

def triEdges (a b l : ℝ) (i : Fin 3) : Edge :=
  if i.val=0 then segmentEdge (a,b-l) (a,b)
  else if i.val=1 then segmentEdge (a-l,b) (a,b)
  else segmentEdge (a-l,b) (a,b-l)

theorem triangleBorder {a b l : ℝ} (p : 0 < l) :
    frontier (triXY a b l) ⊆ ⋃ i : Fin 3, (triEdges a b l i).point '' Icc (0:ℝ) 1 := by
  rintro ⟨x,y⟩ h
  obtain ⟨mem,notIn⟩ := h
  have m := (closedTri a b l).closure_eq ▸ mem
  change x ≤ a ∧ y ≤ b ∧ a+b-l ≤ x+y at m
  have n : ¬ (x<a ∧ y<b ∧ a+b-l < x+y) := by
    intro z
    apply notIn
    have sub : triInterior a b l ⊆ triXY a b l := fun _ q => ⟨q.1.le,q.2.1.le,q.2.2.le⟩
    exact interior_maximal sub (openTri a b l) z
  have select (t : ℝ) (lo : 0 ≤ t) (u : t ≤ 1) (i : Fin 3)
      (h : (triEdges a b l i).point t = (x,y)) :
      (x,y) ∈ ⋃ i : Fin 3, (triEdges a b l i).point '' Icc (0:ℝ) 1 :=
    Set.mem_iUnion.mpr ⟨i,⟨t,⟨lo,u⟩,h⟩⟩
  by_cases e : x=a
  · have z : b-l ≤ y := by linarith [m.2.2]
    refine select ((y-(b-l))/l) (by positivity) ((div_le_iff₀ p).mpr (by linarith [m.2.1])) 0 ?_
    subst x
    simp [triEdges,segmentEdge]
    field_simp
    ring
  by_cases f : y=b
  · have z : a-l ≤ x := by linarith [m.2.2]
    refine select ((x-(a-l))/l) (by positivity) ((div_le_iff₀ p).mpr (by linarith [m.1])) 1 ?_
    subst y
    simp [triEdges,segmentEdge]
    field_simp
    ring
  have eq : a+b-l = x+y := le_antisymm m.2.2
    (le_of_not_gt fun h => n ⟨lt_of_le_of_ne m.1 e,lt_of_le_of_ne m.2.1 f,h⟩)
  have z : a-l ≤ x := by linarith [m.2.1]
  refine select ((x-(a-l))/l) (by positivity) ((div_le_iff₀ p).mpr (by linarith [m.1])) 2 ?_
  simp [triEdges,segmentEdge]
  constructor <;> field_simp <;> nlinarith [eq]
