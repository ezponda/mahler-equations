import ArticleOne.I4ContactoAngleScoreMarginReal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

theorem volumePeriodicWindow (V : Set ℝ) (mv : MeasurableSet V)
    (period : Function.Periodic (V.indicator (fun _ => (1:ℝ))) 1) (t x : ℝ) :
    volume (V ∩ Ioc t (t+1)) = volume (V ∩ Ioc x (x+1)) := by
  have intEq (y : ℝ) :
      ∫ v in y..y+1, V.indicator (fun _ => (1:ℝ)) v =
        (volume (V ∩ Ioc y (y+1))).toReal := by
    rw [intervalIntegral.integral_of_le (by linarith),integral_indicator mv,
      Measure.restrict_restrict mv,integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ]
  have finite (y : ℝ) : volume (V ∩ Ioc y (y+1)) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono inter_subset_right)
  apply (ENNReal.toReal_eq_toReal_iff' (finite t) (finite x)).mp
  rw [← intEq t,← intEq x]
  exact period.intervalIntegral_add_eq t x

theorem uniformPhase_translate (V : Set ℝ) (mv : MeasurableSet V)
    (period : Function.Periodic (V.indicator (fun _ => (1:ℝ))) 1) (x : ℝ) :
    uniformPhase ((fun v => v+x) ⁻¹' V) = uniformPhase V := by
  have ms : Measurable (fun v => v+x) := measurable_id.add measurable_const
  rw [uniformPhase,Measure.restrict_apply (ms mv),Measure.restrict_apply mv]
  have e : ((fun v => v+x) ⁻¹' V) ∩ Ioc 0 1 =
      (fun v => x+v) ⁻¹' (V ∩ Ioc x (x+1)) := by
    ext v
    simp [add_comm]
  rw [e,measure_preimage_add]
  simpa only [zero_add] using volumePeriodicWindow V mv period x 0

def scoreSignEvent (s : ℤ) := {x : ℝ | signPhase x = s}

theorem measurableSet_scoreSignEvent (s : ℤ) : MeasurableSet (scoreSignEvent s) :=
  measurable_signPhase (measurableSet_singleton s)

theorem scoreSignPeriodic (s : ℤ) :
    Function.Periodic ((scoreSignEvent s).indicator (fun _ => (1:ℝ))) 1 := by
  intro v
  have eq : signPhase (v+1) = signPhase v := by simpa only [Int.cast_one] using signPeriod v 1
  by_cases h : signPhase v = s
  · have hh : v+1 ∈ scoreSignEvent s := eq.trans h
    rw [Set.indicator_of_mem hh,Set.indicator_of_mem (show v ∈ scoreSignEvent s from h)]
  · have hh : v+1 ∉ scoreSignEvent s := fun z => h (eq.symm.trans z)
    rw [Set.indicator_of_notMem hh,Set.indicator_of_notMem (show v ∉ scoreSignEvent s from h)]

theorem signPhase_values (x : ℝ) : signPhase x = 1 ∨ signPhase x = -1 := by
  unfold signPhase
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem signPositiveArc :
    scoreSignEvent 1 ∩ Ioc (-(1/4:ℝ)) (3/4) =
      Ioo (-(1/4:ℝ)) (1/4) ∪ {3/4} := by
  ext x
  constructor
  · rintro ⟨hit,hx⟩
    by_cases h : x < 1/4
    · exact Or.inl ⟨hx.1,h⟩
    by_cases e : x = 3/4
    · exact Or.inr e
    have q : ⌊2*x+1/2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast;linarith,by push_cast;linarith [lt_of_le_of_ne hx.2 e]⟩
    change signPhase x = 1 at hit
    norm_num [signPhase,q] at hit
  · rintro (h|h)
    · have q : ⌊2*x+1/2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast;linarith [h.1],by push_cast;linarith [h.2]⟩
      refine ⟨?_,h.1,h.2.le.trans (by norm_num)⟩
      change signPhase x = 1
      unfold signPhase
      rw [q]
      norm_num
    · have e : x = 3/4 := h
      subst x
      exact ⟨by norm_num [scoreSignEvent,signPhase],by norm_num,le_rfl⟩

theorem uniformPhase_sign_one (x : ℝ) :
    uniformPhase {v | signPhase (v+x) = 1} = 1/2 := by
  have eq : {v | signPhase (v+x) = 1} = (fun v => v+x) ⁻¹' scoreSignEvent 1 := rfl
  rw [eq,uniformPhase_translate _ (measurableSet_scoreSignEvent 1) (scoreSignPeriodic 1),
    uniformPhase,Measure.restrict_apply (measurableSet_scoreSignEvent 1)]
  have l := volumePeriodicWindow (scoreSignEvent 1) (measurableSet_scoreSignEvent 1)
    (scoreSignPeriodic 1) 0 (-(1/4))
  have d : Disjoint (Ioo (-(1/4:ℝ)) (1/4)) ({3/4} : Set ℝ) := by
    refine Set.disjoint_left.mpr ?_
    intro v h eq
    have e : v = 3/4 := eq
    subst v
    norm_num at h
  rw [zero_add,show -(1/4:ℝ)+1=3/4 by norm_num,signPositiveArc,
    measure_union d (measurableSet_singleton _),measure_singleton,add_zero,Real.volume_Ioo] at l
  rw [l]
  norm_num [ENNReal.ofReal_div_of_pos]
