import ArticleOne.I4ContactoAngleDyadicCost
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.ToLin
open Real MeasureTheory Set Matrix
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

def wx : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![1/2,1/2;1/2,-1/2]

lemma wxApply (z : ℝ × ℝ) : wx z = ((z.1+z.2)/2,(z.1-z.2)/2) := by
  rw [wx,Matrix.toLin_finTwoProd_apply]
  congr 1 <;> ring

lemma wxDet : LinearMap.det wx = -(1/2 : ℝ) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),wx]
  simp
  norm_num [Matrix.det_fin_two]

theorem areaCoordinates (s : Set (ℝ × ℝ)) : area (wx ⁻¹' s) = 2*area s := by
  have : area.IsAddHaarMeasure := by unfold area;infer_instance
  rw [Measure.addHaar_preimage_linearMap area (by rw [wxDet];norm_num),wxDet]
  norm_num

lemma wxQMP : Measure.QuasiMeasurePreserving wx area area := by
  have : area.IsAddHaarMeasure := by unfold area;infer_instance
  refine ⟨wx.continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar area (by rw [wxDet];norm_num)]
  intro s hs
  exact Measure.smul_absolutelyContinuous hs

lemma rectCoordinate (x y W D : ℝ) :
    rectWV x y W D = wx ⁻¹' (Icc x (x+W) ×ˢ Icc y (y+D)) := by
  ext z
  rw [mem_preimage,wxApply]
  rfl
