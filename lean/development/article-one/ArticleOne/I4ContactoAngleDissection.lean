import ArticleOne.I4ContactoAngleTipArea
open MeasureTheory Real
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

def container (R : ℝ) : Set (ℝ × ℝ) := {z | |z.2| < z.1 ∧ z.1 < R}

def stripArea (l t : ℝ) : ℝ :=
  if t ≤ l then 2*l*t-t^2 else if t ≤ 2*l then (2*l-t)^2 else 0

def posSet (T : Triangle) : Set (ℝ × ℝ) := {z | Inside T z.1 z.2}
def negSet (T : Triangle) : Set (ℝ × ℝ) := {z | Negative T z.1 z.2}

lemma measurableStrip (T : Triangle) (t : ℝ) : MeasurableSet (stripSet T t) := by
  unfold stripSet Strip
  have m (a b : (ℝ × ℝ) → ℝ) (ha : Continuous a) (hb : Continuous b) :
      MeasurableSet {z | a z < b z} := measurableSet_lt ha.measurable hb.measurable
  exact (m (fun _ => 0) (fun z => T.c-z.1) (by fun_prop) (by fun_prop)).inter
    ((m (fun _ => t-T.leg) (fun z => T.c-z.1) (by fun_prop) (by fun_prop)).inter
    ((m (fun z => T.c-z.1) (fun _ => t) (by fun_prop) (by fun_prop)).inter
     (m (fun z => |z.2-T.v|) (fun z => T.leg-(T.c-z.1)) (by fun_prop) (by fun_prop))))

theorem stripsBound {ι κ : Type} [Countable ι] [Countable κ] {R t : ℝ}
    (P : ι → Triangle) (N : κ → Triangle)
    (pl : ∀ i, 0 ≤ (P i).leg) (nl : ∀ i, 0 ≤ (N i).leg) (pt : 0 ≤ t)
    (box : ∀ i, (P i).leg + |(P i).v| ≤ (P i).c)
    (top : ∀ i, (P i).c + (P i).leg ≤ R)
    (sep : Pairwise fun i j => Separate (P i) (P j))
    (cross : ∀ i j, Disjoint (posSet (P i)) (negSet (N j)))
    (cov : container R ≤ᵐ[area] (⋃ i, posSet (P i)) ∪ (⋃ j, negSet (N j))) :
    (∑' i, ENNReal.ofReal (stripArea (P i).leg t)) ≤
      (∑' i, ENNReal.ofReal ((min t (P i).leg)^2)) +
      (∑' j, ENNReal.ofReal (min (2*(N j).leg*t) ((N j).leg^2))) := by
  have dis : Pairwise (Function.onFun Disjoint (fun i => stripSet (P i) t)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z a b
    change Strip (P i) t z.1 z.2 at a
    change Strip (P j) t z.1 z.2 at b
    rcases le_total (P i).c (P j).c with h|h
    · exact stripDisjoint (sep ne) h a b
    exact stripDisjoint (sep ne.symm) h b a
  have eq := measure_iUnion (μ := area) dis (fun i => measurableStrip (P i) t)
  simp_rw [stripMeasureAll _ pt (pl _)] at eq
  change _ = (∑' i, ENNReal.ofReal (stripArea (P i).leg t)) at eq
  rw [← eq]
  have sub : (⋃ i, stripSet (P i) t) ≤ᵐ[area] (⋃ i, posTip (P i) t) ∪ (⋃ j, negTip (N j) t) := by
    filter_upwards [cov] with z h hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    have e : z ∈ container R := stripContained (box i) (top i) hi
    rcases h e with u|v
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp u
      have ne : i ≠ j := by
        rintro rfl
        exact (not_lt_of_ge hi.1.le) (sub_neg.mpr hj.1)
      exact Or.inl (Set.mem_iUnion.mpr ⟨j,hj,(lastTip (sep ne) hi hj).2⟩)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp v
    exact Or.inr (Set.mem_iUnion.mpr ⟨j,hj,(lastNegative
      (fun a b u v => by
        have e : (a,b) ∈ posSet (P i) := u
        exact Set.disjoint_left.mp (cross i j) e v) hi hj).2⟩)
  refine (measure_mono_ae sub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun i => (posTipMeasure _ pt (pl i)).le))
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun j => negTipBound _ pt (nl j)))
