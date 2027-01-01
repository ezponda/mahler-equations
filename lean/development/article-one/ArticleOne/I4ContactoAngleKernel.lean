import ArticleOne.I4ContactoAnglePerimeter
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Real MeasureTheory Set intervalIntegral
open scoped Interval
namespace I4Contacto.Angles
noncomputable section

def kernel (x : ℝ) :=
  if x ≤ 1 then x-x^2 else if x ≤ 2 then ((2-x)^2-1)/2 else -1/2

def weightedKernel (g x : ℝ) := kernel x * x^(-1-g)

theorem kernelIntegral {g : ℝ} (pg : 0 < g) (hg : g < 1) :
    IntegrableOn (weightedKernel g) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), weightedKernel g x) =
      (3-(2:ℝ)^(2-g))/(g*(1-g)*(2-g)) := by
  let f₀ := fun x : ℝ => x^(-g)-x^(1-g)
  let f₁ := fun x : ℝ => (3/2)*x^(-1-g)-2*x^(-g)+(1/2)*x^(1-g)
  let f₂ := fun x : ℝ => (-1/2)*x^(-1-g)
  have e₀ : EqOn (weightedKernel g) f₀ (Ioc 0 1) := by
    intro x h
    obtain ⟨px,l⟩ := h
    have a : x * x^(-1-g) = x^(-g) := by
      conv_lhs => arg 1; rw [← rpow_one x]
      rw [← rpow_add px,show 1+(-1-g) = -g by ring]
    have b : x^2 * x^(-1-g) = x^(1-g) := by
      rw [← rpow_natCast,← rpow_add px]
      norm_num
      congr 1
      ring
    simp [weightedKernel,kernel,l,f₀,sub_mul,a,b]
  have e₁ : EqOn (weightedKernel g) f₁ (Ioc 1 2) := by
    intro x h
    obtain ⟨px,l⟩ := h
    have p : 0 < x := by linarith
    have a : x * x^(-1-g) = x^(-g) := by
      conv_lhs => arg 1; rw [← rpow_one x]
      rw [← rpow_add p,show 1+(-1-g) = -g by ring]
    have b : x^2 * x^(-1-g) = x^(1-g) := by
      rw [← rpow_natCast,← rpow_add p]
      norm_num
      congr 1
      ring
    rw [weightedKernel,kernel,if_neg (not_le_of_gt px),if_pos l,div_mul_eq_mul_div]
    calc
      _ = (3/2)*x^(-1-g)-2*(x*x^(-1-g))+(1/2)*(x^2*x^(-1-g)) := by ring
      _ = _ := by rw [a,b]
  have e₂ : EqOn (weightedKernel g) f₂ (Ioi 2) := by
    intro x h
    have a : ¬ x ≤ (2:ℝ) := not_le_of_gt h
    have b : ¬ x ≤ (1:ℝ) := by linarith [show 2 < x from h]
    simp [weightedKernel,kernel,a,b,f₂]
  have i₀ : IntervalIntegrable f₀ volume 0 1 :=
    (intervalIntegrable_rpow' (by linarith)).sub (intervalIntegrable_rpow' (by linarith))
  have small : (0:ℝ) ∉ uIcc 1 2 := by norm_num [uIcc]
  have v₁ : IntervalIntegrable (fun x : ℝ => x^(-1-g)) volume 1 2 :=
    intervalIntegrable_rpow (Or.inr small)
  have v₂ : IntervalIntegrable (fun x : ℝ => x^(-g)) volume 1 2 := intervalIntegrable_rpow' (by linarith)
  have v₃ : IntervalIntegrable (fun x : ℝ => x^(1-g)) volume 1 2 := intervalIntegrable_rpow' (by linarith)
  have i₁ : IntervalIntegrable f₁ volume 1 2 := ((v₁.const_mul _).sub (v₂.const_mul _)).add (v₃.const_mul _)
  have i₂ : IntegrableOn f₂ (Ioi 2) := (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
  have j₀ := i₀.1.congr_fun e₀.symm measurableSet_Ioc
  have j₁ := i₁.1.congr_fun e₁.symm measurableSet_Ioc
  have j₂ := i₂.congr_fun e₂.symm measurableSet_Ioi
  have split : Ioi (0:ℝ) = Ioc 0 1 ∪ (Ioc 1 2 ∪ Ioi 2) := by
    rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2),Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)]
  have d₀ : Disjoint (Ioc (0:ℝ) 1) (Ioc 1 2 ∪ Ioi 2) := by
    rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
    exact Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx.2) hy
  have d₁ : Disjoint (Ioc (1:ℝ) 2) (Ioi 2) :=
    Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx.2) hy
  rw [split]
  refine ⟨j₀.union (j₁.union j₂),?_⟩
  rw [setIntegral_union d₀ (measurableSet_Ioc.union measurableSet_Ioi) j₀ (j₁.union j₂),
    setIntegral_union d₁ measurableSet_Ioi j₁ j₂,
    setIntegral_congr_fun measurableSet_Ioc e₀,setIntegral_congr_fun measurableSet_Ioc e₁,
    setIntegral_congr_fun measurableSet_Ioi e₂,← integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  unfold f₀ f₁ f₂
  rw [intervalIntegral.integral_sub (intervalIntegrable_rpow' (by linarith)) (intervalIntegrable_rpow' (by linarith)),
    intervalIntegral.integral_add ((v₁.const_mul _).sub (v₂.const_mul _)) (v₃.const_mul _),
    intervalIntegral.integral_sub (v₁.const_mul _) (v₂.const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [MeasureTheory.integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
  rw [integral_rpow (Or.inl (by linarith)),integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inr ⟨by linarith,small⟩),integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith))]
  norm_num [zero_rpow (show -g+1 ≠ 0 by linarith),zero_rpow (show 1-g+1 ≠ 0 by linarith)]
  rw [show -1-g+1 = -g by ring,show -g+1=1-g by ring,show 1-g+1=2-g by ring]
  have a : (2:ℝ)^(1-g) = 2*2^(-g) := by rw [sub_eq_add_neg,rpow_add (by norm_num),rpow_one]
  have b : (2:ℝ)^(2-g) = 4*2^(-g) := by
    rw [sub_eq_add_neg,rpow_add (by norm_num)]
    norm_num
  rw [a,b]
  field_simp [show g ≠ 0 by linarith,show 1-g ≠ 0 by linarith,show 2-g ≠ 0 by linarith]
  ring
