import ArticleOne.I4ContactoAngleBoundaryBins
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

lemma rectOpenArea (x y W D : ℝ) (pW : 0 ≤ W) :
    area (rectOpen x y W D) = ENNReal.ofReal (W*D) := by
  rw [rectOpen,area,Measure.prod_prod,volume_Ioo,volume_Ioo,
    add_sub_cancel_left,add_sub_cancel_left,ENNReal.ofReal_mul pW]

lemma aeAvoidVertical (a : ℝ) : ∀ᵐ z : ℝ × ℝ ∂area, z.1 ≠ a := by
  rw [ae_iff]
  have e : {z : ℝ × ℝ | ¬ z.1 ≠ a} = {a} ×ˢ Set.univ := by ext z; simp
  rw [e,area,Measure.prod_prod,measure_singleton,zero_mul]

lemma aeAvoidHorizontal (a : ℝ) : ∀ᵐ z : ℝ × ℝ ∂area, z.2 ≠ a := by
  rw [ae_iff]
  have e : {z : ℝ × ℝ | ¬ z.2 ≠ a} = Set.univ ×ˢ {a} := by ext z; simp
  rw [e,area,Measure.prod_prod,measure_singleton,mul_zero]

lemma closedRectAE (x y W D : ℝ) :
    Icc x (x+W) ×ˢ Icc y (y+D) ≤ᵐ[area] rectOpen x y W D := by
  filter_upwards [aeAvoidVertical x,aeAvoidVertical (x+W),aeAvoidHorizontal y,aeAvoidHorizontal (y+D)]
    with z a b c d h
  exact ⟨⟨lt_of_le_of_ne h.1.1 a.symm,lt_of_le_of_ne h.1.2 b⟩,
    ⟨lt_of_le_of_ne h.2.1 c.symm,lt_of_le_of_ne h.2.2 d⟩⟩

theorem thinRectangle {x y W D t g : ℝ} (pW : 0 < W) (pD : 0 < D)
    (pt : 0 < t) (tw : t ≤ W) (td : t ≤ D) (small : W=t ∨ D=t) (hg : g < 1) :
    ∃ (ι : Type) (_ : Countable ι) (T : ι → Triangle), RectangleDissection T T x y W D ∧
      (Summable fun i => (T i).leg^(2-g)) ∧
      (∑' i, (T i).leg^(2-g)) ≤ (1+768/(1-(2:ℝ)^(-(1-g))))*(W+D)*t^(1-g) := by
  let F := rectOpen x y W D
  let S : Finset (Fin 4) := Finset.univ
  let E := rectangleEdges x y W D
  have op : IsOpen F := isOpen_Ioo.prod isOpen_Ioo
  have e : area F = ENNReal.ofReal (W*D) := rectOpenArea _ _ _ _ pW.le
  have bd : frontier F ⊆ ⋃ i ∈ S, (E i).point '' Icc (0:ℝ) 1 := by
    simpa [S,E] using rectOpenBorder (x:=x) (y:=y) pW pD
  have f := fill t pt F op
  have r : wx ⁻¹' F ⊆ rectWV x y W D := by
    rw [rectCoordinate]
    intro z hz
    exact ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have ae : rectWV x y W D ≤ᵐ[area] wx ⁻¹' F := by
    rw [rectCoordinate]
    exact wxQMP.ae (closedRectAE x y W D)
  obtain ⟨sum,le⟩ := dyadicCost pt hg op (e ▸ ENNReal.ofReal_ne_top) S E bd
  refine ⟨_,inferInstance,_,⟨f.pl,f.nl,fun i => (f.pSub i).trans r,fun i => (f.nSub i).trans r,
    f.positiveDisjoint,f.negativeDisjoint,f.cross,ae.trans f.cover⟩,sum,?_⟩
  have sides : ∑ i ∈ S, (E i).length = 2*(W+D) := by
    let a : Empty → ℝ := Empty.elim
    have eq := polygonLength (x:=x) (y:=y) (∅ : Finset Empty) a a a pW.le pD.le (by simp)
    simpa [polygonIndex,polygonEdges,S,E,Finset.sum_disjSum] using eq
  rw [e,ENNReal.toReal_ofReal (by positivity),sides] at le
  have sc : S.card=4 := by simp [S]
  rw [sc] at le
  have one : (2:ℝ)^(-(1-g)) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have pd : 0 < 1-(2:ℝ)^(-(1-g)) := by linarith
  have h : W*D ≤ (W+D)*t := by rcases small with rfl|rfl <;> nlinarith
  have main := mul_le_mul_of_nonneg_right h (rpow_nonneg pt.le (-g))
  have ee : t*t^(-g)=t^(1-g) := by
    conv_lhs => arg 1; rw [← rpow_one t]
    rw [← rpow_add pt,sub_eq_add_neg]
  refine le.trans ?_
  have h₂ : (64*t^(1-g)*(2*(W+D)+t*4))/(1-(2:ℝ)^(-(1-g))) ≤
      (768/(1-(2:ℝ)^(-(1-g))))*(W+D)*t^(1-g) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ pd.le
    have m : 0 ≤ t^(1-g) := rpow_nonneg pt.le _
    nlinarith [mul_le_mul_of_nonneg_right tw m,mul_le_mul_of_nonneg_right td m]
  have m : (W*D)*t^(-g) ≤ (W+D)*t^(1-g) := by rwa [mul_assoc (W+D),ee] at main
  linarith [add_le_add m h₂]
