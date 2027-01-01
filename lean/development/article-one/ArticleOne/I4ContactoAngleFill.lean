import ArticleOne.I4ContactoAngleCoordinates
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def gridTriangle (t : ℝ) (u : GridSquare) : Triangle :=
  let r := mesh t u.level
  ⟨(u.col+u.row+1 : ℤ)*r,(u.col-u.row : ℤ)*r,r⟩

lemma gridPositive (t : ℝ) (u : GridSquare) (z : ℝ × ℝ) :
    z ∈ posSet (gridTriangle t u) ↔ wx z ∈ gridOpen t u ∧ (gridTriangle t u).c < z.1 := by
  let r := mesh t u.level
  rw [wxApply]
  have e : (gridTriangle t u).c = ((u.col:ℝ)+u.row+1)*r := by simp [gridTriangle,r]
  have f : (gridTriangle t u).v = ((u.col:ℝ)-u.row)*r := by simp [gridTriangle,r]
  change ((gridTriangle t u).c < z.1 ∧ |z.2-(gridTriangle t u).v| <
    r-(z.1-(gridTriangle t u).c)) ↔
      ((u.col*r < (z.1+z.2)/2 ∧ (z.1+z.2)/2 < ((u.col:ℝ)+1)*r) ∧
       (u.row*r < (z.1-z.2)/2 ∧ (z.1-z.2)/2 < ((u.row:ℝ)+1)*r)) ∧ (gridTriangle t u).c < z.1
  rw [e,f,abs_lt]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,a⟩
  rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,h⟩
  exact ⟨h,by linarith,by linarith⟩

lemma gridNegative (t : ℝ) (u : GridSquare) (z : ℝ × ℝ) :
    z ∈ negSet (gridTriangle t u) ↔ wx z ∈ gridOpen t u ∧ z.1 < (gridTriangle t u).c := by
  let r := mesh t u.level
  rw [wxApply]
  have e : (gridTriangle t u).c = ((u.col:ℝ)+u.row+1)*r := by simp [gridTriangle,r]
  have f : (gridTriangle t u).v = ((u.col:ℝ)-u.row)*r := by simp [gridTriangle,r]
  change (z.1 < (gridTriangle t u).c ∧ |z.2-(gridTriangle t u).v| <
    r-((gridTriangle t u).c-z.1)) ↔
      ((u.col*r < (z.1+z.2)/2 ∧ (z.1+z.2)/2 < ((u.col:ℝ)+1)*r) ∧
       (u.row*r < (z.1-z.2)/2 ∧ (z.1-z.2)/2 < ((u.row:ℝ)+1)*r)) ∧ z.1 < (gridTriangle t u).c
  rw [e,f,abs_lt]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,a⟩
  rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,h⟩
  exact ⟨h,by linarith,by linarith⟩

structure Filling {ι : Type} (P N : ι → Triangle) (F : Set (ℝ × ℝ)) : Prop where
  pl : ∀ i, 0 < (P i).leg
  nl : ∀ j, 0 < (N j).leg
  pSub : ∀ i, posSet (P i) ⊆ F
  nSub : ∀ j, negSet (N j) ⊆ F
  positiveDisjoint : Pairwise (Function.onFun Disjoint (posSet ∘ P))
  negativeDisjoint : Pairwise (Function.onFun Disjoint (negSet ∘ N))
  cross : ∀ i j, Disjoint (posSet (P i)) (negSet (N j))
  cover : F ≤ᵐ[area] (⋃ i, posSet (P i)) ∪ (⋃ j, negSet (N j))

theorem fill (t : ℝ) (pt : 0 < t) (F : Set (ℝ × ℝ)) (op : IsOpen F) :
    let T := fun u : {u // selected t F u} => gridTriangle t u.val
    Filling T T (wx ⁻¹' F) := by
  dsimp only
  have p (u : {u // selected t F u}) : 0 < (gridTriangle t u.val).leg := by unfold gridTriangle mesh;positivity
  have c : ∀ᵐ z : ℝ × ℝ ∂area, ∀ u : GridSquare, z.1 ≠ (gridTriangle t u).c := by
    apply ae_all_iff.mpr
    intro u
    rw [ae_iff]
    have e : {z : ℝ × ℝ | ¬ z.1 ≠ (gridTriangle t u).c} = {(gridTriangle t u).c} ×ˢ Set.univ := by ext z; simp
    rw [e,area,Measure.prod_prod,measure_singleton,zero_mul]
  refine ⟨p,p,?_,?_,?_,?_,?_,?_⟩
  · exact fun u z hz => u.property.1 (gridOpenSub t _ ((gridPositive t _ z).mp hz).1)
  · exact fun u z hz => u.property.1 (gridOpenSub t _ ((gridNegative t _ z).mp hz).1)
  · intro u v ne
    exact Set.disjoint_left.mpr fun z a b => Set.disjoint_left.mp (selectedDisjoint pt F ne)
      ((gridPositive t _ z).mp a).1 ((gridPositive t _ z).mp b).1
  · intro u v ne
    exact Set.disjoint_left.mpr fun z a b => Set.disjoint_left.mp (selectedDisjoint pt F ne)
      ((gridNegative t _ z).mp a).1 ((gridNegative t _ z).mp b).1
  · intro u v
    apply Set.disjoint_left.mpr
    intro z a b
    have x := (gridPositive t _ z).mp a
    have y := (gridNegative t _ z).mp b
    by_cases h : u=v
    · subst v
      exact x.2.not_gt y.2
    exact Set.disjoint_left.mp (selectedDisjoint pt F h) x.1 y.1
  filter_upwards [wxQMP.ae (gridCover pt op),c] with z h e hz
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp (h hz)
  rcases lt_or_gt_of_ne (e u.val) with x|x
  · exact Or.inr (Set.mem_iUnion.mpr ⟨u,(gridNegative t _ z).mpr ⟨hu,x⟩⟩)
  exact Or.inl (Set.mem_iUnion.mpr ⟨u,(gridPositive t _ z).mpr ⟨hu,x⟩⟩)
