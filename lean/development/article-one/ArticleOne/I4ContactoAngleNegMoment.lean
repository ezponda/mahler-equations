import ArticleOne.I4ContactoAngleMoment
open Real MeasureTheory Set intervalIntegral
open scoped Interval
namespace I4Contacto.Angles
noncomputable section

theorem negFull {g r : ℝ} (pg : 0 < g) (hg : g < 1) (pr : 0 < r) :
    IntegrableOn (negMoment g r) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), negMoment g r t) ≤ r^(2-g)*(2/(1-g)+1/g) := by
  let f := negMoment g r
  let u := fun t : ℝ => (2*r)*t^(-g)
  let v := fun t : ℝ => r^2*t^(-1-g)
  have bd₀ (t : ℝ) (pt : 0 < t) : |f t| ≤ u t := by
    have e : t*t^(-1-g) = t^(-g) := by
      conv_lhs => arg 1; rw [← rpow_one t]
      rw [← rpow_add pt,show 1+(-1-g) = -g by ring]
    have w := mul_le_mul_of_nonneg_right (min_le_left (2*r*t) (r^2))
      (rpow_nonneg pt.le (-1-g))
    unfold f negMoment u
    rw [abs_of_nonneg (by positivity)]
    exact w.trans_eq (by rw [mul_assoc (2*r),e])
  have bd₁ (t : ℝ) (pt : 0 < t) : |f t| ≤ v t := by
    unfold f negMoment v
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg pt.le _)
  have meas : Measurable f := by unfold f negMoment; fun_prop
  have i₀ : IntegrableOn u (Ioc 0 r) :=
    ((intervalIntegrable_rpow' (a:=0) (b:=r) (by linarith : -1 < -g)).const_mul (2*r)).1
  have i₁ : IntegrableOn v (Ioi r) := (integrableOn_Ioi_rpow_of_lt (by linarith) pr).const_mul _
  have j₀ : IntegrableOn f (Ioc 0 r) :=
    i₀.mono' meas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht => by simpa [Real.norm_eq_abs] using bd₀ t ht.1))
  have j₁ : IntegrableOn f (Ioi r) :=
    i₁.mono' meas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t ht => by simpa [Real.norm_eq_abs] using bd₁ t (pr.trans ht)))
  rw [← Ioc_union_Ioi_eq_Ioi pr.le]
  refine ⟨j₀.union j₁,?_⟩
  change (∫ t in Ioc 0 r ∪ Ioi r, f t) ≤ _
  have dis : Disjoint (Ioc (0:ℝ) r) (Ioi r) := Set.disjoint_left.mpr
    (fun _ ht hn => ht.2.not_gt hn)
  have cut := setIntegral_union dis measurableSet_Ioi j₀ j₁
  rw [cut]
  have e₀ := setIntegral_mono_on j₀ i₀ measurableSet_Ioc (fun t ht => (le_abs_self _).trans (bd₀ t ht.1))
  have e₁ := setIntegral_mono_on j₁ i₁ measurableSet_Ioi (fun t ht => (le_abs_self _).trans (bd₁ t (pr.trans ht)))
  refine (add_le_add e₀ e₁).trans ?_
  unfold u v
  rw [← intervalIntegral.integral_of_le pr.le,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)),MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) pr,
    show -g+1=1-g by ring, show -1-g+1= -g by ring,
    zero_rpow (by linarith : 1-g ≠ 0),sub_zero]
  have a : r*r^(1-g)=r^(2-g) := by
    conv_lhs => arg 1; rw [← rpow_one r]
    rw [← rpow_add pr,show 1+(1-g)=2-g by ring]
  have b : r^2*r^(-g) = r^(2-g) := by
    rw [← rpow_two,← rpow_add pr]
    rfl
  rw [mul_assoc (2:ℝ),← mul_div_assoc,a,neg_div_neg_eq,← mul_div_assoc (r^2),b]
  exact le_of_eq (by ring)
