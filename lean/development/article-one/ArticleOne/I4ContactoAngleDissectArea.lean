import ArticleOne.I4ContactoAngleDissectMoment
open Real MeasureTheory Set
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

lemma positiveIn {T : Triangle} {R : ℝ} (p : 0 < T.leg) (sub : posSet T ⊆ container R) :
    T.leg+|T.v| ≤ T.c ∧ T.c+T.leg ≤ R := by
  constructor
  · by_contra! h
    let d := min T.leg (T.leg+|T.v|-T.c)/4
    have pd : 0 < d := div_pos (lt_min p (by linarith)) (by norm_num)
    have h₀ : 4*d ≤ T.leg := by unfold d; nlinarith [min_le_left T.leg (T.leg+|T.v|-T.c)]
    have h₁ : 4*d ≤ T.leg+|T.v|-T.c := by unfold d; nlinarith [min_le_right T.leg (T.leg+|T.v|-T.c)]
    let v := if 0 ≤ T.v then T.v+(T.leg-2*d) else T.v-(T.leg-2*d)
    have a : |v| = |T.v|+T.leg-2*d := by
      unfold v
      split_ifs with h
      · rw [abs_of_nonneg h,abs_of_nonneg (by linarith)]
        ring
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      ring
    have b : |v-T.v| = T.leg-2*d := by
      unfold v
      split_ifs
      · rw [add_sub_cancel_left,abs_of_nonneg (by linarith)]
      rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg (by linarith)]
    have u : (T.c+d,v) ∈ posSet T := ⟨by linarith,by dsimp;rw [b];linarith⟩
    have contra : |v| < T.c+d := (sub u).1
    linarith
  by_contra! h
  let w := (max R T.c + (T.c+T.leg))/2
  have a : max R T.c < T.c+T.leg := max_lt h (by linarith)
  have last : (w,T.v) ∈ posSet T := by
    change T.c < w ∧ |T.v-T.v| < T.leg-(w-T.c)
    rw [sub_self,abs_zero]
    exact ⟨by unfold w;linarith [le_max_right R T.c],by unfold w;linarith⟩
  have u : w < R := (sub last).2
  unfold w at u
  linarith [le_max_left R T.c]

lemma negativeIn {T : Triangle} {R : ℝ} (p : 0 < T.leg) (sub : negSet T ⊆ container R) :
    T.leg ≤ R := by
  have a : T.c ≤ R := by
    by_contra! h
    let w := (max R (T.c-T.leg)+T.c)/2
    have le : max R (T.c-T.leg) < T.c := max_lt h (by linarith)
    have u : (w,T.v) ∈ negSet T := by
      change w < T.c ∧ |T.v-T.v| < T.leg-(T.c-w)
      rw [sub_self,abs_zero]
      exact ⟨by unfold w;linarith,by unfold w;linarith [le_max_right R (T.c-T.leg)]⟩
    have q : w < R := (sub u).2
    unfold w at q
    linarith [le_max_left R (T.c-T.leg)]
  have b : T.leg ≤ T.c := by
    by_contra! h
    let w := (min 0 T.c+(T.c-T.leg))/2
    have le : T.c-T.leg < min 0 T.c := lt_min (by linarith) (by linarith)
    have u : (w,T.v) ∈ negSet T := by
      change w < T.c ∧ |T.v-T.v| < T.leg-(T.c-w)
      rw [sub_self,abs_zero]
      exact ⟨by unfold w;linarith [min_le_right 0 T.c],by unfold w;linarith⟩
    have q : |T.v| < w := (sub u).1
    unfold w at q
    linarith [abs_nonneg T.v,min_le_left 0 T.c]
  exact b.trans a

lemma posSlices (T : Triangle) : posSet T = slices T.c (T.c+T.leg) T.v (-1) (T.leg+T.c) := by
  ext z
  change T.c < z.1 ∧ |z.2-T.v| < T.leg-(z.1-T.c) ↔
    (T.c < z.1 ∧ z.1 < T.c+T.leg) ∧ |z.2-T.v| < -1*z.1+(T.leg+T.c)
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨a,by linarith [abs_nonneg (z.2-T.v)]⟩,by linarith⟩
  rintro ⟨⟨a,_⟩,b⟩
  exact ⟨a,by linarith⟩

lemma negSlices (T : Triangle) : negSet T = slices (T.c-T.leg) T.c T.v 1 (T.leg-T.c) := by
  ext z
  change z.1 < T.c ∧ |z.2-T.v| < T.leg-(T.c-z.1) ↔
    (T.c-T.leg < z.1 ∧ z.1 < T.c) ∧ |z.2-T.v| < 1*z.1+(T.leg-T.c)
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨by linarith [abs_nonneg (z.2-T.v)],a⟩,by linarith⟩
  rintro ⟨⟨_,a⟩,b⟩
  exact ⟨a,by linarith⟩

lemma measurableSlices (a b v s k : ℝ) : MeasurableSet (slices a b v s k) :=
  (measurable_fst measurableSet_Ioo).inter (measurableSet_lt
    (show Measurable (fun z : ℝ × ℝ => |z.2-v|) by fun_prop)
    ((measurable_const.mul measurable_fst).add measurable_const))

lemma posArea (T : Triangle) (p : 0 ≤ T.leg) : area (posSet T) = ENNReal.ofReal (T.leg^2) := by
  rw [posSlices,sliceMeasure (by linarith) (fun _ hx => by linarith [hx.2])]
  congr 1
  ring

lemma negArea (T : Triangle) (p : 0 ≤ T.leg) : area (negSet T) = ENNReal.ofReal (T.leg^2) := by
  rw [negSlices,sliceMeasure (by linarith) (fun _ hx => by linarith [hx.1])]
  congr 1
  ring

lemma containerArea {R : ℝ} (p : 0 ≤ R) : area (container R) = ENNReal.ofReal (R^2) := by
  rw [← negArea ⟨R,0,R⟩ p]
  congr 1
  ext z
  change |z.2| < z.1 ∧ z.1 < R ↔ z.1 < R ∧ |z.2-0| < R-(R-z.1)
  simp [and_comm]

structure Dissection {ι κ : Type} (P : ι → Triangle) (N : κ → Triangle) (R : ℝ) : Prop where
  pl : ∀ i, 0 < (P i).leg
  nl : ∀ j, 0 < (N j).leg
  pSub : ∀ i, posSet (P i) ⊆ container R
  nSub : ∀ j, negSet (N j) ⊆ container R
  positiveDisjoint : Pairwise (Function.onFun Disjoint (posSet ∘ P))
  negativeDisjoint : Pairwise (Function.onFun Disjoint (negSet ∘ N))
  cross : ∀ i j, Disjoint (posSet (P i)) (negSet (N j))
  cover : container R ≤ᵐ[area] (⋃ i, posSet (P i)) ∪ (⋃ j, negSet (N j))

theorem areaBalance {ι κ : Type} [Countable ι] [Countable κ] {P : ι → Triangle}
    {N : κ → Triangle} {R : ℝ} (pR : 0 ≤ R) (ds : Dissection P N R)
    (sp : Summable fun i => (P i).leg^2) (sn : Summable fun i => (N i).leg^2) :
    R^2 = (∑' i, (P i).leg^2) + ∑' j, (N j).leg^2 := by
  have sub : ((⋃ i, posSet (P i)) ∪ (⋃ j, negSet (N j))) ⊆ container R :=
    union_subset (iUnion_subset ds.pSub) (iUnion_subset ds.nSub)
  have eq := le_antisymm (measure_mono_ae ds.cover) (measure_mono sub)
  have dis : Disjoint (⋃ i, posSet (P i)) (⋃ j, negSet (N j)) :=
    disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr (ds.cross i)
  have mp (i) : MeasurableSet (posSet (P i)) := by rw [posSlices]; exact measurableSlices _ _ _ _ _
  have mn (j) : MeasurableSet (negSet (N j)) := by rw [negSlices]; exact measurableSlices _ _ _ _ _
  have ep := measure_iUnion (μ := area) (f:=fun i => posSet (P i)) ds.positiveDisjoint mp
  have en := measure_iUnion (μ := area) (f:=fun i => negSet (N i)) ds.negativeDisjoint mn
  rw [measure_union dis (MeasurableSet.iUnion mn),ep,en,containerArea pR] at eq
  simp_rw [posArea _ (ds.pl _).le,negArea _ (ds.nl _).le] at eq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) sp,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) sn,
      ← ENNReal.ofReal_add (tsum_nonneg (fun _ => sq_nonneg _)) (tsum_nonneg (fun _ => sq_nonneg _))] at eq
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (add_nonneg
    (tsum_nonneg (fun _ => sq_nonneg _)) (tsum_nonneg (fun _ => sq_nonneg _)))).mp eq
