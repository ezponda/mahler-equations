import ArticleOne.I4ContactoAngleThin
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

lemma aeAvoidDiagonal (a : ℝ) : ∀ᵐ z : ℝ × ℝ ∂area, z.1+z.2 ≠ a := by
  rw [ae_iff]
  have e : {z : ℝ × ℝ | ¬ z.1+z.2 ≠ a} = {z : ℝ × ℝ | z.1+z.2=a} := by ext z; simp
  have ms : MeasurableSet {z : ℝ × ℝ | z.1+z.2=a} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  rw [e,area,Measure.prod_apply ms]
  have fiber (x : ℝ) : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1+z.2=a} = {a-x} := by
    ext z
    change x+z=a ↔ z ∈ ({a-x}:Set ℝ)
    rw [Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp_rw [fiber,measure_singleton,lintegral_zero]

lemma closedTriAE (a b l : ℝ) : triXY a b l ≤ᵐ[area] triInterior a b l := by
  filter_upwards [aeAvoidVertical a,aeAvoidHorizontal b,aeAvoidDiagonal (a+b-l)]
    with z ha hb hc h
  exact ⟨lt_of_le_of_ne h.1 ha,lt_of_le_of_ne h.2.1 hb,lt_of_le_of_ne h.2.2 hc.symm⟩

lemma complementArea {ι : Type} (x y W D : ℝ) (s : Finset ι) (a b l : ι → ℝ) :
    area (Icc x (x+W) ×ˢ Icc y (y+D) \ ⋃ i ∈ s, triInterior (a i) (b i) (l i)) =
      area (complement x y W D s a b l) := by
  apply le_antisymm ?_ (measure_mono ?_)
  · have h := ae_all_iff.mpr (fun i : ↥s => closedTriAE (a i) (b i) (l i))
    apply measure_mono_ae
    filter_upwards [closedRectAE x y W D,h] with z hr ht hz
    refine ⟨hr hz.1,fun u => ?_⟩
    obtain ⟨i,hi,e⟩ := Set.mem_iUnion₂.mp u
    exact hz.2 (Set.mem_iUnion₂.mpr ⟨i,hi,ht ⟨i,hi⟩ e⟩)
  intro z hz
  change z ∈ rectOpen x y W D ∧ z ∉ ⋃ i ∈ s, triXY (a i) (b i) (l i) at hz
  refine ⟨⟨Ioo_subset_Icc_self hz.1.1,Ioo_subset_Icc_self hz.1.2⟩,fun h => ?_⟩
  obtain ⟨i,hi,u⟩ := Set.mem_iUnion₂.mp h
  exact hz.2 (Set.mem_iUnion₂.mpr ⟨i,hi,u.1.le,u.2.1.le,u.2.2.le⟩)

theorem perimeterInterior {ι : Type} {x y W D t : ℝ} (pt : 0 < t)
    (w : 0 ≤ W) (d : 0 ≤ D)
    (s u : Finset ι) (sub : s ⊆ u) (a b l : ι → ℝ)
    (retained : ∀ i ∈ u, t ≤ l i)
    (sep : ∀ i ∈ s, ∀ j ∈ u, i ≠ j → Separate (fromXY (a i) (b i) (l i)) (fromXY (a j) (b j) (l j)))
    (inner : ∀ i ∈ s, x ≤ a i-l i ∧ a i ≤ x+W ∧ y ≤ b i-l i ∧ b i ≤ y+D) :
    (t/2)*(∑ i ∈ s, l i) ≤
      2*(area (complement x y W D u a b l)).toReal + ((u \ s).card:ℝ)*(t/2)^2 := by
  let T := fun i => fromXY (a i) (b i) (l i)
  let Q := rectWV x y W D
  have inside (i) (hi : i ∈ s) : stripSet (T i) (t/2) ⊆ Q := by
    intro z hz
    have e := stripInBox (T i) (t/2) hz
    have hx := inner i hi
    have f₁ : ((T i).c+(T i).v-(T i).leg)/2 = a i-l i := by dsimp [T,fromXY];ring
    have f₂ : ((T i).c-(T i).v-(T i).leg)/2 = b i-l i := by dsimp [T,fromXY];ring
    rw [f₁,f₂] at e
    dsimp [T,fromXY] at e
    exact ⟨⟨le_trans hx.1 e.1.1,by linarith [e.1.2,hx.2.1]⟩,
      ⟨le_trans hx.2.2.1 e.2.1,by linarith [e.2.2,hx.2.2.2]⟩⟩
  have bound := stripCharge s u T (show 0 ≤ t/2 by positivity)
    (fun i hi => by dsimp [T,fromXY]; linarith [retained i (sub hi)])
    (fun i hi => pt.le.trans (retained i hi))
    (fun i hi j hj h => sep i hi j (Finset.union_eq_right.mpr sub ▸ hj) h) Q inside
  have areaEq : area (Q \ ⋃ j ∈ u, posSet (T j)) =
      2*area (complement x y W D u a b l) := by
    unfold Q
    simp only [rectCoordinate, T,← trianglePreimage,← preimage_iUnion,← preimage_sdiff,
      areaCoordinates,complementArea]
  rw [areaEq] at bound
  have f : area (complement x y W D u a b l) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    calc
      _ ≤ area (Icc x (x+W) ×ˢ Icc y (y+D)) := by
        apply measure_mono
        exact fun _ hz => ⟨Ioo_subset_Icc_self hz.1.1,Ioo_subset_Icc_self hz.1.2⟩
      _ = _ := rect _ _ _ _ w
  rw [← ENNReal.ofReal_toReal f,← (show ENNReal.ofReal (2:ℝ)=2 by norm_num),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at bound
  let A := (area (complement x y W D u a b l)).toReal
  have en : 0 ≤ 2*A := by unfold A;positivity
  have em : (0:ℝ) ≤ (u.card:ℝ)*(t/2)^2 := by positivity
  change _ ≤ ENNReal.ofReal (2*A) + ENNReal.ofReal ((u.card:ℝ)*(t/2)^2) at bound
  rw [← ENNReal.ofReal_add en em] at bound
  have h := (ENNReal.ofReal_le_ofReal_iff (add_nonneg en em)).mp bound
  change ∑ i ∈ s, (2*l i*(t/2)-(t/2)^2) ≤ _ at h
  change (t/2)*(∑ i ∈ s, l i) ≤ 2*A + ((u \ s).card:ℝ)*(t/2)^2
  have n : (u.card:ℝ) = s.card + (u \ s).card := by exact_mod_cast (card_sdiff_add_card_eq_card sub).symm.trans (Nat.add_comm _ _)
  have each : (∑ i ∈ s, (t/2)*l i) ≤
      ∑ i ∈ s, (2*l i*(t/2)-(t/2)^2-(t/2)^2) := by
    apply sum_le_sum
    intro i hi
    nlinarith [mul_le_mul_of_nonneg_right (retained i (sub hi)) pt.le]
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at each
  nlinarith only [each,h,congrArg (fun z : ℝ => z*(t/2)^2) n]
