import ArticleOne.I4ContactoAngleLowerCut
import ArticleOne.I4ContactoAngleBoundary
open Real MeasureTheory Set Finset
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

def fromXY (a b l : ℝ) : Triangle := ⟨a+b-l,a-b,l⟩

lemma trianglePreimage (a b l : ℝ) : wx ⁻¹' triInterior a b l = posSet (fromXY a b l) := by
  ext z
  rw [Set.mem_preimage,wxApply]
  change ((z.1+z.2)/2 < a ∧ (z.1-z.2)/2 < b ∧ a+b-l < (z.1+z.2)/2+(z.1-z.2)/2) ↔
    a+b-l < z.1 ∧ |z.2-(a-b)| < l-(z.1-(a+b-l))
  rw [abs_lt]
  constructor
  · rintro ⟨u,v,w⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  rintro ⟨u,v,w⟩
  exact ⟨by linarith,by linarith,by linarith⟩

lemma triangleArea (a b l : ℝ) (p : 0 ≤ l) :
    area (triInterior a b l) = ENNReal.ofReal (l^2/2) := by
  have e := (trianglePreimage a b l) ▸ areaCoordinates (triInterior a b l)
  rw [posArea _ p] at e
  have f : area (triInterior a b l) ≠ ∞ := by
    intro h
    rw [h,ENNReal.mul_top (by norm_num)] at e
    exact ENNReal.ofReal_ne_top e
  apply_fun ENNReal.toReal at e
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofNat] at e
  change l^2 = _ at e
  rw [← ENNReal.ofReal_toReal f]
  congr 1
  linarith

lemma triangleBox {a b l : ℝ} :
    triXY a b l ⊆ Icc (a-l) a ×ˢ Icc (b-l) b := by
  intro z h
  change z.1 ≤ a ∧ z.2 ≤ b ∧ a+b-l ≤ z.1+z.2 at h
  exact ⟨⟨by linarith [h.2.1,h.2.2],h.1⟩,⟨by linarith [h.1,h.2.2],h.2.1⟩⟩

theorem verticalBin {ι : Type} (S : Finset ι) (a b l : ι → ℝ)
    {r x y D : ℝ} (pr : 0 < r) (pd : 0 ≤ D)
    (bounds : ∀ i ∈ S, r/2 ≤ l i ∧ l i ≤ r)
    (cross : ∀ i ∈ S, a i-l i ≤ x ∧ x ≤ a i)
    (reach : ∀ i ∈ S, b i-l i ≤ y+D ∧ y ≤ b i)
    (dis : (S : Set ι).PairwiseDisjoint fun i => triInterior (a i) (b i) (l i)) :
    (S.card:ℝ)*r ≤ 16*(D+2*r) := by
  let L := fun i => triInterior (a i) (b i) (l i)
  have sub : (⋃ i ∈ S, L i) ⊆ Icc (x-r) (x-r+2*r) ×ˢ Icc (y-r) (y-r+(D+2*r)) := by
    intro z hz
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hz
    have e := triangleBox (show z ∈ triXY (a i) (b i) (l i) from ⟨h.1.le,h.2.1.le,h.2.2.le⟩)
    have r := (bounds i hi).2
    exact ⟨⟨by linarith [e.1.1,(cross i hi).2],by linarith [e.1.2,(cross i hi).1]⟩,
      ⟨by linarith [e.2.1,(reach i hi).2],by linarith [e.2.2,(reach i hi).1]⟩⟩
  have h := measure_mono (μ:=area) sub
  rw [measure_biUnion_finset dis (fun i _ => (openTri _ _ _).measurableSet),rect _ _ _ _ (by positivity)] at h
  have e : (∑ i ∈ S, area (L i)) = ENNReal.ofReal (∑ i ∈ S, (l i)^2/2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (by intro i hi; positivity)]
    exact sum_congr rfl fun i hi => triangleArea _ _ _ (by linarith [(bounds i hi).1])
  rw [e] at h
  have z := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have low : (S.card:ℝ)*(r^2/8) ≤ ∑ i ∈ S, (l i)^2/2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ r/2) (bounds i hi).1 2]
  apply le_of_mul_le_mul_right _ (show 0 < r/8 by positivity)
  nlinarith only [z,low]
