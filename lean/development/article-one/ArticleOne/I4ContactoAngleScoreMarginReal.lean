import ArticleOne.I4ContactoAngleScoreSampling
import Mathlib.MeasureTheory.Function.Floor
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def uniformPhase : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure uniformPhase := by
  constructor
  rw [uniformPhase,Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

theorem measurable_signPhase : Measurable signPhase := by
  unfold signPhase
  have h : Measurable (fun x : ℝ => ⌊2*x+1/2⌋) :=
    ((measurable_const.mul measurable_id).add measurable_const).floor
  refine Measurable.ite ?_ measurable_const measurable_const
  have e : {x : ℝ | ⌊2*x+1/2⌋ % 2 = 0} =
      (fun x : ℝ => ⌊2*x+1/2⌋) ⁻¹' {k : ℤ | k % 2 = 0} := rfl
  rw [e]
  exact h ((Set.to_countable _).measurableSet)

theorem measurableSet_signMarginFail {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ}
    (m : Measurable f) (d : ℝ) : MeasurableSet {ω | ¬ signMargin (f ω) d} := by
  have e : {ω | ¬ signMargin (f ω) d} =
      ⋃ k : ℤ, {ω | |(2*f ω+1/2)-k| ≤ 2*d} := by
    ext x
    simp [signMargin,not_lt]
  rw [e]
  refine MeasurableSet.iUnion fun k => ?_
  have h : Measurable (fun ω => (2*f ω+1/2)-(k:ℝ)) :=
    ((measurable_const.mul m).add measurable_const).sub measurable_const
  exact measurableSet_le (by simpa only [Real.norm_eq_abs] using h.norm) measurable_const

theorem uniformPhase_margin (a d : ℝ) (pd : 0 ≤ d) (small : d ≤ 1/4) :
    uniformPhase {v | ¬ signMargin (v+a) d} ≤ ENNReal.ofReal (8*d) := by
  let k₀ : ℤ := ⌊2*a+1/2⌋
  let U := Finset.Icc (0:ℤ) 3
  let C (k : ℤ) := ((k+k₀:ℤ):ℝ)/2-a-1/4
  let I (k : ℤ) := Set.Icc (C k-d) (C k+d)
  have incl : {v | ¬ signMargin (v+a) d} ∩ Set.Ioc (0:ℝ) 1 ⊆ ⋃ k ∈ U, I k := by
    intro v hv
    have vd : ¬ ∀ k : ℤ, 2*d < |(2*(v+a)+1/2)-k| := hv.1
    push Not at vd
    obtain ⟨k,hd⟩ := vd
    have vl : 0 < v := hv.2.1
    have vu : v ≤ 1 := hv.2.2
    have lo : (k₀:ℝ) ≤ 2*a+1/2 := Int.floor_le _
    have hi : 2*a+1/2 < (k₀:ℝ)+1 := Int.lt_floor_add_one _
    rw [abs_le] at hd
    have kl : (-(1:ℤ):ℝ) < ((k-k₀:ℤ):ℝ) := by push_cast;linarith
    have kh : ((k-k₀:ℤ):ℝ) < (4:ℤ) := by push_cast;linarith
    have kl' : -(1:ℤ) < k-k₀ := by exact_mod_cast kl
    have kh' : k-k₀ < 4 := by exact_mod_cast kh
    refine mem_iUnion₂.mpr ⟨k-k₀,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    change C (k-k₀)-d ≤ v ∧ v ≤ C (k-k₀)+d
    dsimp only [C]
    rw [sub_add_cancel]
    constructor <;> linarith
  have m : Measurable (fun v : ℝ => v+a) := measurable_id.add measurable_const
  rw [uniformPhase,Measure.restrict_apply (measurableSet_signMarginFail m d)]
  refine (measure_mono incl).trans ((measure_biUnion_finset_le U _).trans_eq ?_)
  have piece (k : ℤ) : volume (I k) = ENNReal.ofReal (2*d) := by
    dsimp only [I]
    rw [Real.volume_Icc]
    congr 1
    ring
  simp only [piece,sum_const,nsmul_eq_mul,U,Int.card_Icc]
  norm_num
  ring
