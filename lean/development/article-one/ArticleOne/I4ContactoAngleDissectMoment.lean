import ArticleOne.I4ContactoAngleStripMoment
open Real MeasureTheory Set
open scoped ENNReal
namespace I4Contacto.Angles
noncomputable section

lemma posScaled {g l : ℝ} (pl : 0 < l) :
    EqOn (posMoment g l) (fun t => l^(1-g)*weightedKernel g (l⁻¹*t)) (Ioi 0) := by
  intro t ht
  have pt : 0 < t := ht
  dsimp [posMoment,weightedKernel]
  rw [show t/l=l⁻¹*t by ring,mul_rpow (by positivity) pt.le,inv_rpow (le_of_lt pl),← rpow_neg pl.le]
  have e : l^(1-g)*l^(-(-1-g)) = l^2 := by
    rw [← rpow_add pl,show 1-g+-(-1-g)=2 by ring,rpow_two]
  calc
    _ = (l^(1-g)*l^(-(-1-g)))*kernel (l⁻¹*t)*t^(-1-g) := by rw [e]
    _ = _ := by ring

lemma posNorm {g l : ℝ} (pl : 0 < l) :
    (∫ t in Ioi (0:ℝ), ‖posMoment g l t‖) =
      l^(2-g)*(∫ t in Ioi (0:ℝ), ‖weightedKernel g t‖) := by
  have e : EqOn (fun t => ‖posMoment g l t‖) (fun t => l^(1-g)*‖weightedKernel g (l⁻¹*t)‖) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [posScaled pl ht,norm_mul,Real.norm_of_nonneg (by positivity)]
  rw [setIntegral_congr_fun measurableSet_Ioi e,MeasureTheory.integral_const_mul,
    integral_comp_mul_left_Ioi (fun t => ‖weightedKernel g t‖) _ (inv_pos.mpr pl)]
  simp only [mul_zero,inv_inv,smul_eq_mul,← mul_assoc]
  congr 1
  conv_lhs => arg 2; rw [← rpow_one l]
  rw [← rpow_add pl,show 1-g+1=2-g by ring]

lemma absoluteSeries {ι : Type} [Countable ι] {μ : Measure ℝ} (f : ι → ℝ → ℝ)
    (meas : ∀ i, Measurable (f i)) (int : ∀ i, Integrable (f i) μ)
    (sm : Summable fun i => ∫ t, ‖f i t‖ ∂μ) :
    Integrable (fun t => ∑' i, f i t) μ ∧ (∫ t, ∑' i, f i t ∂μ) = ∑' i, ∫ t, f i t ∂μ := by
  have eq (i) : ∫⁻ t, ‖f i t‖ₑ ∂μ = ENNReal.ofReal (∫ t, ‖f i t‖ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (int i).norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    congr with t
    exact (ofReal_norm _).symm
  have fin : (∑' i, ∫⁻ t, ‖f i t‖ₑ ∂μ) < ∞ := by
    simp_rw [eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) sm]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨(Measurable.tsum meas).aestronglyMeasurable,?_⟩,
    integral_tsum (fun i => (int i).1) fin.ne⟩
  apply lt_of_le_of_lt ?_ fin
  rw [← lintegral_tsum (fun i => (meas i).enorm.aemeasurable)]
  apply lintegral_mono
  intro t
  exact enorm_tsum_le_tsum_enorm

theorem integratedStrips {ι κ : Type} [Countable ι] [Countable κ] {g R : ℝ}
    (P : ι → Triangle) (N : κ → Triangle)
    (pg : 0 < g) (hg : g < 1) (pR : 0 < R) (entropy : (2:ℝ)^(2-g)=3)
    (pl : ∀ i, 0 < (P i).leg) (nl : ∀ i, 0 < (N i).leg)
    (pCap : ∀ i, 2*(P i).leg ≤ R) (nCap : ∀ i, (N i).leg ≤ R)
    (sp : Summable fun i => (P i).leg^(2-g)) (sn : Summable fun j => (N j).leg^(2-g))
    (strip : ∀ t ≥ 0, (∑' i, ENNReal.ofReal (stripArea (P i).leg t)) ≤
      (∑' i, ENNReal.ofReal ((min t (P i).leg)^2)) +
      (∑' j, ENNReal.ofReal (min (2*(N j).leg*t) ((N j).leg^2)))) :
    (R^(-g)/g)*(∑' i, (P i).leg^2) ≤ (2/(1-g)+1/g)*(∑' j, (N j).leg^(2-g)) := by
  let T := Ioc (0:ℝ) (R/2)
  let f := fun i t => 2*posMoment g (P i).leg t
  let h := fun j t => negMoment g (N j).leg t
  have sm : T ⊆ Ioi 0 := fun _ h => h.1
  have mi : (T : Set ℝ) ≤ᵐ[(volume : Measure ℝ)] Ioi 0 := Filter.Eventually.of_forall fun _ h => sm h
  have fi (i) : IntegrableOn (f i) T := (((posFull pg hg (pl i)).1).mono_set sm).const_mul 2
  have hi (j) : IntegrableOn (h j) T := ((negFull pg hg (nl j)).1).mono_set sm
  have hn (j) (t : ℝ) (pt : 0 < t) : 0 ≤ h j t := by unfold h negMoment; have e := nl j; positivity
  have m (i) : (R^(-g)/g)*(P i).leg^2 ≤ ∫ t in T, f i t := by
    unfold f
    rw [MeasureTheory.integral_const_mul]
    have b := posMomentLower pg hg (pl i) (pCap i) entropy
    have e : (P i).leg^2*R^(-g)/(2*g) = (R^(-g)/g)*(P i).leg^2/2 := by ring
    rw [e] at b
    nlinarith
  have ub (j) : (∫ t in T, h j t) ≤ (2/(1-g)+1/g)*(N j).leg^(2-g) := by
    apply (setIntegral_mono_set (negFull pg hg (nl j)).1 ?_ mi).trans
    · simpa [mul_comm] using (negFull pg hg (nl j)).2
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => hn j t ht)
  let K := ∫ t in Ioi (0:ℝ), ‖weightedKernel g t‖
  have fst : Summable fun i => ∫ t in T, ‖f i t‖ := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _
      ((sp.mul_left K).mul_left 2)
    intro i
    unfold f
    simp_rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [MeasureTheory.integral_const_mul]
    have le := setIntegral_mono_set (posFull pg hg (pl i)).1.norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) mi
    rw [posNorm (pl i)] at le
    nlinarith only [le]
  have snd : Summable fun j => ∫ t in T, ‖h j t‖ := by
    have e (j) : (∫ t in T, ‖h j t‖) = ∫ t in T, h j t :=
      setIntegral_congr_fun measurableSet_Ioc fun t (ht : t ∈ T) => Real.norm_of_nonneg (hn j t ht.1)
    simp_rw [e]
    refine Summable.of_nonneg_of_le ?_ ub (sn.mul_left _)
    intro j
    rw [← e]
    exact integral_nonneg fun _ => norm_nonneg _
  have k : Measurable kernel := by
    unfold kernel
    apply Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop)
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const
  have fm (i) : Measurable (f i) := by
    unfold f posMoment
    exact measurable_const.mul ((measurable_const.mul (k.comp (measurable_id.div_const _))).mul (by fun_prop))
  have hm (j) : Measurable (h j) := by unfold h negMoment; fun_prop
  obtain ⟨F,Fe⟩ := absoluteSeries f fm fi fst
  obtain ⟨V,Ve⟩ := absoluteSeries h hm hi snd
  have le : (∫ t in T, ∑' i, f i t) ≤ ∫ t in T, ∑' j, h j t := by
    apply integral_mono_ae F V
    change ∀ᵐ t : ℝ ∂volume.restrict T, (∑' i, f i t) ≤ ∑' j, h j t
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t (ht : t ∈ T) =>
      momentIneq P N pg pR pl nl (fun i => by linarith [pCap i]) nCap sp sn strip t ht.1)
  rw [Fe,Ve] at le
  have sp' := squareSummable (fun i => (P i).leg) pg pR pl (fun i => by linarith [pCap i]) sp
  rw [← sp'.tsum_mul_left,← sn.tsum_mul_left]
  exact ((Summable.tsum_le_tsum m (sp'.mul_left _)
    (hasSum_integral_of_summable_integral_norm fi fst).summable).trans le).trans
    (Summable.tsum_le_tsum ub (hasSum_integral_of_summable_integral_norm hi snd).summable (sn.mul_left _))
