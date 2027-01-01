import ArticleOne.I4ContactoAngleScoreVector
import ArticleOne.I4ContactoAngleScoreDistance
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def scoreJoint (t : ℝ) (b c : Bool) : Set ℝ :=
  {v | scoreBit v = b ∧ scoreBit (v+t) = c}

theorem measurableSet_scoreJoint (t : ℝ) (b c : Bool) : MeasurableSet (scoreJoint t b c) :=
  (measurable_scoreBit (measurableSet_singleton b)).inter
    ((measurable_scoreBit.comp (measurable_id.add measurable_const)) (measurableSet_singleton c))

theorem scoreBit_period (x : ℝ) (k : ℤ) : scoreBit (x+k) = scoreBit x := by
  unfold scoreBit
  rw [signPeriod]

theorem scoreJoint_period (t : ℝ) (b c : Bool) :
    Function.Periodic ((scoreJoint t b c).indicator (fun _ => (1:ℝ))) 1 := by
  intro v
  have a : scoreBit (v+1) = scoreBit v := by
    simpa only [Int.cast_one] using scoreBit_period v 1
  have a' : scoreBit (v+1+t) = scoreBit (v+t) := by
    rw [show v+1+t=(v+t)+1 by ring]
    simpa only [Int.cast_one] using scoreBit_period (v+t) 1
  have eq : v+1 ∈ scoreJoint t b c ↔ v ∈ scoreJoint t b c := by simp [scoreJoint,a,a']
  by_cases z : v ∈ scoreJoint t b c
  · rw [indicator_of_mem (eq.mpr z),indicator_of_mem z]
  · rw [indicator_of_notMem (fun g => z (eq.mp g)),indicator_of_notMem z]

theorem scoreBit_arc {x : ℝ} (l : -(1/4:ℝ) < x) (h : x < 3/4) :
    scoreBit x = true ↔ x < 1/4 := by
  by_cases top : x < 1/4
  · have q : ⌊2*x+1/2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast;linarith,by push_cast;linarith⟩
    rw [scoreBit,signPhase,q]
    norm_num [top]
  · have q : ⌊2*x+1/2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast;linarith,by push_cast;linarith⟩
    rw [scoreBit,signPhase,q]
    norm_num [top]

theorem uniformPhase_joint_nonneg {t : ℝ} (pt : 0 ≤ t) (ht : t ≤ 1/2) :
    uniformPhase (scoreJoint t true true) = ENNReal.ofReal (1/2-t) := by
  let V := scoreJoint t true true
  have mV : MeasurableSet V := measurableSet_scoreJoint _ _ _
  have per := volumePeriodicWindow V mV (scoreJoint_period t true true) 0 (-(1/4))
  have inter : V ∩ Ioo (-(1/4:ℝ)) (3/4) = Ioo (-(1/4:ℝ)) (1/4-t) := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,hx⟩
      have u := (scoreBit_arc hx.1 hx.2).mp a
      have w := (scoreBit_arc (x:=x+t) (by linarith [hx.1]) (by linarith)).mp b
      exact ⟨hx.1,by linarith⟩
    · intro hx
      have q : x < 1/4 := by linarith [hx.2]
      exact ⟨⟨(scoreBit_arc hx.1 (by linarith)).mpr q,
        (scoreBit_arc (x:=x+t) (by linarith [hx.1]) (by linarith)).mpr (by linarith [hx.2])⟩,
        hx.1,by linarith⟩
  have eq : volume (V ∩ Ioc (-(1/4:ℝ)) (3/4)) = volume (V ∩ Ioo (-(1/4:ℝ)) (3/4)) :=
    measure_congr (Filter.EventuallyEq.inter Filter.EventuallyEq.rfl Ioo_ae_eq_Ioc.symm)
  rw [uniformPhase,Measure.restrict_apply mV]
  rw [zero_add,show -(1/4:ℝ)+1=3/4 by norm_num] at per
  rw [per,eq,inter,Real.volume_Ioo]
  congr 1
  ring

theorem uniformPhase_joint_true (t : ℝ) :
    uniformPhase (scoreJoint t true true) = ENNReal.ofReal (1/2-circleDistance t) := by
  let y := t-(round t:ℤ)
  have hy : circleDistance t = |y| := rfl
  have e : scoreJoint t true true = scoreJoint y true true := by
    ext v
    have q : scoreBit (v+t) = scoreBit (v+y) := by
      rw [show v+t=(v+y)+(round t:ℤ) by unfold y;ring,scoreBit_period]
    simp [scoreJoint,q]
  rw [e,hy]
  have up : |y| ≤ 1/2 := circleDistance_le_half t
  rcases le_total 0 y with p|p
  · rw [abs_of_nonneg p]
    exact uniformPhase_joint_nonneg p (by simpa only [abs_of_nonneg p] using up)
  · have eq : (fun v => v+y) ⁻¹' scoreJoint (-y) true true = scoreJoint y true true := by
      ext v
      simp only [mem_preimage,scoreJoint,mem_setOf_eq,add_neg_cancel_right, and_comm]
    have w := uniformPhase_translate (scoreJoint (-y) true true) (measurableSet_scoreJoint _ _ _)
      (scoreJoint_period _ _ _) y
    rw [eq] at w
    rw [w,abs_of_nonpos p]
    exact uniformPhase_joint_nonneg (by linarith) (by simpa only [abs_of_nonpos p] using up)

theorem uniformPhase_joint_bound (t : ℝ) (b c : Bool) :
    uniformPhase (scoreJoint t b c) =
      ENNReal.ofReal (if b = c then 1/2-circleDistance t else circleDistance t) := by
  let D := circleDistance t
  have pD : 0 ≤ D := abs_nonneg _
  have hD : D ≤ 1/2 := circleDistance_le_half t
  have half : (1/2:ENNReal) = ENNReal.ofReal (1/2) := by norm_num [ENNReal.ofReal_div_of_pos]
  have sum₁ (b : Bool) :
      uniformPhase (scoreJoint t b true) + uniformPhase (scoreJoint t b false) = 1/2 := by
    have e : scoreJoint t b true ∪ scoreJoint t b false = {v | scoreBit v = b} := by
      ext v
      cases h : scoreBit (v+t) <;> simp [scoreJoint,h]
    have dis : Disjoint (scoreJoint t b true) (scoreJoint t b false) := by
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨h,a⟩ ⟨k,b⟩
      exact (by decide : true ≠ false) (a.symm.trans b)
    rw [← measure_union dis (measurableSet_scoreJoint _ _ _),e]
    simpa only [add_zero] using uniformPhase_bit 0 b
  have sum₂ (c : Bool) :
      uniformPhase (scoreJoint t true c) + uniformPhase (scoreJoint t false c) = 1/2 := by
    have e : scoreJoint t true c ∪ scoreJoint t false c = {v | scoreBit (v+t) = c} := by
      ext v
      cases h : scoreBit v <;> simp [scoreJoint,h]
    have dis : Disjoint (scoreJoint t true c) (scoreJoint t false c) := by
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨a,h⟩ ⟨b,k⟩
      exact (by decide : true ≠ false) (a.symm.trans b)
    rw [← measure_union dis (measurableSet_scoreJoint _ _ _),e,uniformPhase_bit]
  have tt := uniformPhase_joint_true t
  have tf : uniformPhase (scoreJoint t true false) = ENNReal.ofReal D := by
    apply (ENNReal.add_right_inj (a:=ENNReal.ofReal (1/2-D)) ENNReal.ofReal_ne_top).mp
    rw [← tt,sum₁,tt,← ENNReal.ofReal_add (sub_nonneg.mpr hD) pD,sub_add_cancel,half]
  have ft : uniformPhase (scoreJoint t false true) = ENNReal.ofReal D := by
    apply (ENNReal.add_right_inj (a:=ENNReal.ofReal (1/2-D)) ENNReal.ofReal_ne_top).mp
    rw [← tt,sum₂,tt,← ENNReal.ofReal_add (sub_nonneg.mpr hD) pD,sub_add_cancel,half]
  have ff : uniformPhase (scoreJoint t false false) = ENNReal.ofReal (1/2-D) := by
    apply (ENNReal.add_right_inj (a:=ENNReal.ofReal D) ENNReal.ofReal_ne_top).mp
    rw [← ft,sum₁,ft,add_comm,← ENNReal.ofReal_add (sub_nonneg.mpr hD) pD,sub_add_cancel,half]
  cases b <;> cases c <;> simp [tt,tf,ft,ff,D]
