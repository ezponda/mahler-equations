import ArticleOne.I4ContactoAngleKernel
open Real MeasureTheory Set intervalIntegral
open scoped Interval
namespace I4Contacto.Angles
noncomputable section

def posMoment (g l t : ℝ) := l^2*kernel (t/l)*t^(-1-g)
def negMoment (g r t : ℝ) := min (2*r*t) (r^2)*t^(-1-g)

theorem posFull {g l : ℝ} (pg : 0 < g) (hg : g < 1) (pl : 0 < l) :
    IntegrableOn (posMoment g l) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), posMoment g l t) =
      l^(2-g)*((3-(2:ℝ)^(2-g))/(g*(1-g)*(2-g))) := by
  obtain ⟨int,formula⟩ := kernelIntegral pg hg
  have invp : 0 < l⁻¹ := inv_pos.mpr pl
  have f : EqOn (posMoment g l) (fun t => l^(1-g)*weightedKernel g (l⁻¹*t)) (Ioi 0) := by
    intro t ht
    have pt : 0 < t := ht
    dsimp [posMoment,weightedKernel]
    rw [show t/l=l⁻¹*t by ring, mul_rpow invp.le pt.le,inv_rpow (le_of_lt pl),← rpow_neg pl.le]
    have e : l^(1-g)*l^(-(-1-g)) = l^2 := by
      rw [← rpow_add pl,show 1-g+-(-1-g)=2 by ring,rpow_two]
    calc
      _ = (l^(1-g)*l^(-(-1-g)))*kernel (l⁻¹*t)*t^(-1-g) := by rw [e]
      _ = _ := by ring
  have h := (integrableOn_Ioi_comp_mul_left_iff (weightedKernel g) 0 invp).mpr
    (by simpa using int)
  refine ⟨IntegrableOn.congr_fun (h.const_mul _) f.symm measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi f,MeasureTheory.integral_const_mul,
    integral_comp_mul_left_Ioi _ _ invp]
  simp only [mul_zero,inv_inv,smul_eq_mul,formula]
  rw [← mul_assoc,show l ^ (1-g)*l=l^(1-g)*l^((1:ℝ)) from by simp,← rpow_add pl,show 1-g+1=2-g by ring]

theorem posMomentLower {g l R : ℝ} (pg : 0 < g) (hg : g < 1)
    (pl : 0 < l) (size : 2*l ≤ R) (entropy : (2:ℝ)^(2-g)=3) :
    l^2 * R^(-g)/(2*g) ≤ ∫ t : ℝ in Ioc 0 (R/2), posMoment g l t := by
  have pr : 0 < R := by linarith
  obtain ⟨int,formula⟩ := posFull pg hg pl
  have zero : ∫ t in Ioi (0:ℝ), posMoment g l t = 0 := by rw [formula,entropy,sub_self,zero_div,mul_zero]
  have e : EqOn (posMoment g l) (fun t => -(l^2/2)*t^(-1-g)) (Ioi R) := by
    intro t ht
    have b : ¬ t/l ≤ (2:ℝ) := not_le_of_gt ((lt_div_iff₀ pl).mpr (by linarith [show R < t from ht]))
    have a : ¬ t/l ≤ (1:ℝ) := by linarith [lt_of_not_ge b]
    simp [posMoment,kernel,a,b]
    ring
  have tail : ∫ t : ℝ in Ioi R, posMoment g l t = -(l^2/2)*R^(-g)/g := by
    rw [setIntegral_congr_fun measurableSet_Ioi e,MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) pr,show -1-g+1= -g by ring]
    ring
  have non : ∫ t : ℝ in Ioc (R/2) R, posMoment g l t ≤ 0 := by
    apply integral_nonpos_of_ae
    change ∀ᵐ t : ℝ ∂volume.restrict (Ioc (R/2) R), posMoment g l t ≤ 0
    rw [ae_restrict_iff' measurableSet_Ioc]
    apply Filter.Eventually.of_forall
    intro t ht
    have p : 0 < t := by linarith [ht.1]
    have b : 1 < t/l := (lt_div_iff₀ pl).mpr (by linarith [ht.1])
    have k : kernel (t/l) ≤ 0 := by
      unfold kernel
      rw [ite_eq_right b.not_ge]
      split_ifs with h
      · nlinarith [mul_nonneg (show 0 ≤ 2-t/l by linarith) (show 0 ≤ t/l-1 by linarith)]
      · norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) k)
      (rpow_nonneg p.le _)
  have cut {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
      (∫ t in Ioc a b, posMoment g l t) + (∫ t in Ioi b, posMoment g l t) =
        ∫ t in Ioi a, posMoment g l t := by
    rw [← Ioc_union_Ioi_eq_Ioi ab]
    symm
    exact setIntegral_union (Set.disjoint_left.mpr fun x (hx : x ∈ Ioc a b) hy =>
      (not_lt_of_ge hx.2) hy) measurableSet_Ioi
        (int.mono_set (fun _ hx => ha.trans_lt hx.1))
        (int.mono_set (fun _ hx => (ha.trans ab).trans_lt hx))
  have e₁ := cut (show 0 ≤ R/2 by positivity) (show R/2 ≤ R by linarith)
  have e₂ := cut (le_refl 0) (show 0 ≤ R/2 by positivity)
  rw [tail] at e₁
  rw [zero] at e₂
  have eq : l^2*R^(-g)/(2*g) = l^2/2*R^(-g)/g := by ring
  rw [eq]
  have hneg : -(l^2/2)*R^(-g)/g = -(l^2/2*R^(-g)/g) := by ring
  rw [hneg] at e₁
  linarith only [non,e₁,e₂]
