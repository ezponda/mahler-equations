import ArticleOne.I4ContactoAngleAreaThreshold
import ArticleOne.I4ContactoAngleBinSum
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

/-- Cost of completing the open complement, with the boundary triangles counted separately. -/
theorem complementCost {ι : Type} {x y W D t g : ℝ} (pW : 0 < W) (pD : 0 < D)
    (pt : 0 < t) (tw : t ≤ W) (hg : g < 1)
    (s u : Finset ι) (sub : s ⊆ u) (a b l : ι → ℝ)
    (retained : ∀ i ∈ u, t ≤ l i)
    (sep : ∀ i ∈ s, ∀ j ∈ u, i ≠ j → Separate (fromXY (a i) (b i) (l i)) (fromXY (a j) (b j) (l j)))
    (inner : ∀ i ∈ s, x ≤ a i-l i ∧ a i ≤ x+W ∧ y ≤ b i-l i ∧ b i ≤ y+D)
    {C L : ℝ} (count : ((u \ s).card:ℝ)*t ≤ C) (legs : ∑ i ∈ u \ s, l i ≤ L) :
    let F := complement x y W D u a b l
    let A := (area F).toReal
    let T := fun i : {i // selected t F i} => gridTriangle t i.val
    Filling T T (wx ⁻¹' F) ∧ (Summable fun i => (T i).leg^(2-g)) ∧
      (∑' i, (T i).leg^(2-g)) ≤
        A*t^(-g) + 384*t^(1-g)*(W+D+4*A/t+C/2+L)/(1-(2:ℝ)^(-(1-g))) := by
  dsimp only
  let F := complement x y W D u a b l
  let A := (area F).toReal
  have op := openComplement x y W D u a b l
  have f : area F ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono ?_).trans (rect x y W D pW.le).le)
    exact fun _ h => ⟨Ioo_subset_Icc_self h.1.1,Ioo_subset_Icc_self h.1.2⟩
  have bord := polygonBorder (x:=x) (y:=y) u a b l pW pD (fun i hi => pt.trans_le (retained i hi))
  obtain ⟨sum,le⟩ := dyadicCost pt hg op f _ _ bord
  have p := perimeterInterior pt pW.le pD.le s u sub a b l retained sep inner
  have h : ∑ i ∈ s, l i ≤ 4*A/t+C/2 := by
    have e : (4*A/t+C/2)*(t/2)=2*A+C*(t/4) := by
      field_simp <;> ring
    apply le_of_mul_le_mul_right _ (show 0 < t/2 by positivity)
    rw [e]
    have d := mul_le_mul_of_nonneg_right count (show 0 ≤ t/4 by positivity)
    change (t/2)*(∑ i ∈ s, l i) ≤ 2*A+((u \ s).card:ℝ)*(t/2)^2 at p
    nlinarith only [p,d]
  have sums : ∑ i ∈ u, l i ≤ 4*A/t+C/2+L := by
    rw [← sum_sdiff sub]
    linarith only [h,legs]
  have card : (u.card:ℝ)*t ≤ ∑ i ∈ u, l i := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum retained
  refine ⟨fill t pt F op,sum,le.trans ?_⟩
  rw [polygonSize,polygonLength _ _ _ _ pW.le pD.le (fun i hi => pt.le.trans (retained i hi))]
  apply add_le_add_right
  have q := rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (show -(1-g) < 0 by linarith)
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr q.le)
  change 64*t^(1-g)*(2*(W+D)+3*(∑ i ∈ u,l i)+t*((↑(4+3*u.card):ℝ))) ≤ _
  rw [show (384:ℝ)=64*6 by norm_num,mul_right_comm (64:ℝ) 6 _,mul_assoc (64*t^(1-g))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast
  have ee : t*(4+3*(u.card:ℝ))=4*t+3*(t*u.card) := by ring
  rw [ee]
  have b : t*(u.card:ℝ) ≤ 4*A/t+C/2+L := (by simpa [mul_comm] using card : t*(u.card:ℝ) ≤ _).trans sums
  have d0 := pD.le
  linarith only [sums,b,tw,d0]
