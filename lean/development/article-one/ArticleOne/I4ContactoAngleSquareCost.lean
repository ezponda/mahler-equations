import ArticleOne.I4ContactoAngleDissectSharp
open Real MeasureTheory Set
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

structure RectangleDissection {ι κ : Type} (P : ι → Triangle) (N : κ → Triangle)
    (x y W D : ℝ) : Prop where
  pl : ∀ i, 0 < (P i).leg
  nl : ∀ j, 0 < (N j).leg
  pSub : ∀ i, posSet (P i) ⊆ rectWV x y W D
  nSub : ∀ j, negSet (N j) ⊆ rectWV x y W D
  positiveDisjoint : Pairwise (Function.onFun Disjoint (posSet ∘ P))
  negativeDisjoint : Pairwise (Function.onFun Disjoint (negSet ∘ N))
  cross : ∀ i j, Disjoint (posSet (P i)) (negSet (N j))
  cover : rectWV x y W D ≤ᵐ[area] (⋃ i, posSet (P i)) ∪ (⋃ j, negSet (N j))

def squareSide (R : ℝ) (i : Bool) : Triangle :=
  ⟨2*R,if i then R else -R,R⟩

lemma squareSideRegion {R w v : ℝ} (i : Bool) :
    (w,v) ∈ negSet (squareSide R i) ↔
      (if i then R < (w+v)/2 ∧ 0 < (w-v)/2 else 0 < (w+v)/2 ∧ R < (w-v)/2) ∧ w < 2*R := by
  change w < 2*R ∧ |v-(if i then R else -R)| < R-(2*R-w) ↔ _
  rw [abs_lt]
  cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨⟨by linarith,by linarith⟩,a⟩
    rintro ⟨⟨a,b⟩,c⟩
    exact ⟨c,by linarith,by linarith⟩

lemma squareInsideContainer {F : Set (ℝ × ℝ)} {R : ℝ} (of : IsOpen F)
    (sub : F ⊆ rectWV 0 0 R R) : F ⊆ container (2*R) := by
  rintro ⟨w,v⟩ z
  obtain ⟨δ,pδ,ball⟩ := Metric.isOpen_iff.mp of (w,v) z
  have m (a : ℝ) (h : |a| < δ) : (w+a,v) ∈ F := by
    apply ball
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq]
    simp only [dist_self,max_lt_iff]
    exact ⟨by simpa using h,pδ⟩
  have v₀ := sub (m (-δ/2) (by rw [abs_of_neg (by linarith)];linarith))
  have v₁ := sub (m (δ/2) (by rw [abs_of_pos (by linarith)];linarith))
  simp only [rectWV,mem_ofPred_eq,Prod.fst,Prod.snd,mem_Icc,zero_add] at v₀ v₁
  exact ⟨abs_lt.mpr ⟨by linarith [v₀.1.1],by linarith [v₀.2.1]⟩,by linarith [v₁.1.2,v₁.2.2]⟩

lemma isOpenPos (T : Triangle) : IsOpen (posSet T) := by
  unfold posSet Inside
  exact (isOpen_lt (show Continuous (fun _ : ℝ × ℝ => T.c) by fun_prop) continuous_fst).inter
    (isOpen_lt (show Continuous (fun z : ℝ × ℝ => |z.2-T.v|) by fun_prop)
      (show Continuous (fun z : ℝ × ℝ => T.leg-(z.1-T.c)) by fun_prop))

lemma isOpenNeg (T : Triangle) : IsOpen (negSet T) := by
  unfold negSet Negative
  exact (isOpen_lt continuous_fst (show Continuous (fun _ : ℝ × ℝ => T.c) by fun_prop)).inter
    (isOpen_lt (show Continuous (fun z : ℝ × ℝ => |z.2-T.v|) by fun_prop)
      (show Continuous (fun z : ℝ × ℝ => T.leg-(T.c-z.1)) by fun_prop))

set_option maxHeartbeats 600000 in

theorem squareCost {ι κ : Type} [Countable ι] [Countable κ] {P : ι → Triangle}
    {N : κ → Triangle} {R g : ℝ} (pR : 0 < R) (pg : 0 < g) (hg : g < 1)
    (entropy : (2:ℝ)^(2-g)=3) (ds : RectangleDissection P N 0 0 R R)
    (sp : Summable fun i => (P i).leg^(2-g)) (sn : Summable fun j => (N j).leg^(2-g)) :
    R^(2-g) ≤ ∑' j, (N j).leg^(2-g) := by
  let Q : κ ⊕ Bool → Triangle := Sum.elim N (squareSide R)
  have incl (i) := squareInsideContainer (isOpenPos (P i)) (ds.pSub i)
  have nIncl (i) := squareInsideContainer (isOpenNeg (N i)) (ds.nSub i)
  have sIncl (i : Bool) : negSet (squareSide R i) ⊆ container (2*R) := by
    rintro ⟨w,v⟩ hz
    obtain ⟨h,b⟩ := (squareSideRegion i).mp hz
    cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;>
      exact ⟨abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩,b⟩
  have dis (i : Bool) : Disjoint (rectWV 0 0 R R) (negSet (squareSide R i)) := by
    apply Set.disjoint_left.mpr
    rintro ⟨w,v⟩ a b
    simp only [rectWV,mem_ofPred_eq,Prod.fst,Prod.snd,mem_Icc,zero_add] at a
    have h := (squareSideRegion i).mp b
    cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;>
      linarith only [a.1.2,a.2.2,h.1.1,h.1.2]
  have sides : Pairwise (Function.onFun Disjoint (negSet ∘ squareSide R)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro ⟨w,v⟩ a b
    have x := (squareSideRegion i).mp a
    have y := (squareSideRegion j).mp b
    cases i <;> cases j
    · exact ne rfl
    · change (0 < (w+v)/2 ∧ R < (w-v)/2) ∧ w < 2*R at x
      change (R < (w+v)/2 ∧ 0 < (w-v)/2) ∧ w < 2*R at y
      linarith [x.1.2,y.1.1,x.2]
    · change (R < (w+v)/2 ∧ 0 < (w-v)/2) ∧ w < 2*R at x
      change (0 < (w+v)/2 ∧ R < (w-v)/2) ∧ w < 2*R at y
      linarith [x.1.1,y.1.2,x.2]
    exact ne rfl
  have enlarged : Dissection P Q (2*R) := by
    refine ⟨ds.pl,?_,incl,?_,ds.positiveDisjoint,?_,?_,?_⟩
    · rintro (j|i)
      · exact ds.nl j
      exact pR
    · rintro (j|i)
      · exact nIncl j
      exact sIncl i
    · rintro (j|i) (k|l) ne
      · exact ds.negativeDisjoint (fun e => ne (congrArg Sum.inl e))
      · exact (dis l).mono_left (ds.nSub j)
      · exact (dis i).symm.mono_right (ds.nSub k)
      exact sides (fun e => ne (congrArg Sum.inr e))
    · rintro j (k|i)
      · exact ds.cross j k
      exact (dis i).mono_left (ds.pSub j)
    filter_upwards [ds.cover] with z h hz
    obtain ⟨w,v⟩ := z
    change |v| < w ∧ w < 2*R at hz
    have u := abs_lt.mp hz.1
    by_cases a : (w+v)/2 ≤ R
    · by_cases b : (w-v)/2 ≤ R
      · have hk : (w,v) ∈ rectWV 0 0 R R := ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
        rcases h hk with e|e
        · exact Or.inl e
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp e
        exact Or.inr (Set.mem_iUnion.mpr ⟨Sum.inl j,hj⟩)
      exact Or.inr (Set.mem_iUnion.mpr ⟨Sum.inr false,(squareSideRegion false).mpr
        ⟨⟨by linarith,by linarith⟩,hz.2⟩⟩)
    exact Or.inr (Set.mem_iUnion.mpr ⟨Sum.inr true,(squareSideRegion true).mpr
      ⟨⟨by linarith,by linarith⟩,hz.2⟩⟩)
  have sside : Summable fun i : Bool => (squareSide R i).leg^(2-g) := hasSum_fintype _ |>.summable
  have all : Summable fun j => (Q j).leg^(2-g) := sn.sum _ sside
  have main := dissectSharp (show 0 < 2*R by positivity) pg hg entropy enlarged sp all
  rw [Summable.tsum_sum (f := fun i => (Q i).leg^(2-g)) sn sside,mul_rpow (by norm_num) pR.le,entropy] at main
  have b : (∑' i : Bool, (Q (Sum.inr i)).leg^(2-g)) = 2*R^(2-g) := by
    rw [tsum_fintype]
    simp [Q,squareSide,nsmul_eq_mul]
  rw [b] at main
  change 3*R^(2-g) ≤ (∑' j, (N j).leg^(2-g)) + 2*R^(2-g) at main
  linarith
