import ArticleOne.I4ContactoAngleScoreMarginReal
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Count
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def uniformMultiplier (U : ℕ) : Measure (Fin U) := (U:ENNReal)⁻¹ • Measure.count

theorem uniformMultiplier_probability {U : ℕ} (pU : 0 < U) :
    IsProbabilityMeasure (uniformMultiplier U) := by
  constructor
  unfold uniformMultiplier
  rw [Measure.smul_apply,smul_eq_mul,← Finset.coe_univ,Measure.count_apply_finset,card_univ,
    Fintype.card_fin,ENNReal.inv_mul_cancel (by exact_mod_cast pU.ne') (ENNReal.natCast_ne_top U)]

abbrev PhaseSample (U : ℕ) := Fin U × ℝ

def phaseAtom (U : ℕ) : Measure (PhaseSample U) :=
  (uniformMultiplier U).prod uniformPhase

def phaseLaw (ι : Type) [Fintype ι] (U : ℕ) : Measure (ι → PhaseSample U) :=
  Measure.pi (fun _ => phaseAtom U)

theorem phaseLaw_probability {ι : Type} [Fintype ι] {U : ℕ} (pU : 0 < U) :
    IsProbabilityMeasure (phaseLaw ι U) := by
  let : IsProbabilityMeasure (uniformMultiplier U) := uniformMultiplier_probability pU
  have : IsProbabilityMeasure (phaseAtom U) := by unfold phaseAtom; infer_instance
  unfold phaseLaw
  infer_instance

def sampledAngle {ι : Type} {U : ℕ} (θ : ι → ℝ) (ω : ι → PhaseSample U) (i : ι) : ℝ :=
  ((ω i).1.val+1:ℕ)*θ i

def sampledPhase {ι : Type} {U : ℕ} (θ : ι → ℝ) (ω : ι → PhaseSample U)
    (i : ι) (j : ℤ) := (ω i).2+j*sampledAngle θ ω i

def sampledSign {ι : Type} {U : ℕ} (θ : ι → ℝ) (ω : ι → PhaseSample U)
    (i : ι) (j : ℤ) := signPhase (sampledPhase θ ω i j)

theorem measurable_sampledPhase {ι : Type} [Fintype ι] {U : ℕ}
    (θ : ι → ℝ) (i : ι) (j : ℤ) :
    Measurable (fun ω : ι → PhaseSample U => sampledPhase θ ω i j) := by
  unfold sampledPhase sampledAngle
  refine (measurable_snd.comp (measurable_pi_apply i)).add ?_
  have h : Measurable (fun u : Fin U => ((u.val+1:ℕ):ℝ)*θ i) := measurable_of_countable _
  exact measurable_const.mul (h.comp (measurable_fst.comp (measurable_pi_apply i)))

theorem measurable_sampledScore {ι : Type} [Fintype ι] {U : ℕ} (θ : ι → ℝ) (j : ℤ) :
    Measurable (fun ω : ι → PhaseSample U => ∑ i, sampledSign θ ω i j) :=
  Finset.measurable_sum _ fun i _ => measurable_signPhase.comp (measurable_sampledPhase θ i j)

def sampleMarginFail {ι : Type} [Fintype ι] {U : ℕ} (θ : ι → ℝ) (G : ℕ) (d : ℝ) (j : ℤ) :
    Set (ι → PhaseSample U) :=
  ⋃ i, ⋃ h ∈ (Finset.Icc (-(G:ℤ)) G), {ω | ¬signMargin (sampledPhase θ ω i (j+h)) d}

theorem measurableSet_sampleMarginFail {ι : Type} [Fintype ι] {U : ℕ} (θ : ι → ℝ)
    (G : ℕ) (d : ℝ) (j : ℤ) : MeasurableSet (sampleMarginFail (U:=U) θ G d j) :=
  MeasurableSet.iUnion fun i => MeasurableSet.biUnion (Finset.countable_toSet _)
    (fun h _ => measurableSet_signMarginFail (measurable_sampledPhase θ i (j+h)) d)

set_option maxHeartbeats 900000 in
theorem sampleMargin_bound {ι : Type} [Fintype ι] {U : ℕ} (pU : 0 < U)
    (θ : ι → ℝ) (G : ℕ) {d : ℝ} (pd : 0 ≤ d) (small : d ≤ 1/4) (j : ℤ) :
    phaseLaw ι U (sampleMarginFail θ G d j) ≤
      ((Fintype.card ι:ℕ):ENNReal)*((2*G+1:ℕ):ENNReal)*ENNReal.ofReal (8*d) := by
  let : IsProbabilityMeasure (uniformMultiplier U) := uniformMultiplier_probability pU
  have : IsProbabilityMeasure (phaseAtom U) := by unfold phaseAtom; infer_instance
  have step (i : ι) (u : ℤ) :
      phaseLaw ι U {ω | ¬signMargin (sampledPhase θ ω i u) d} ≤ ENNReal.ofReal (8*d) := by
    let B : Set (PhaseSample U) :=
      {x | ¬signMargin (x.2+u*(((x.1.val+1:ℕ):ℝ)*θ i)) d}
    have hf : Measurable (fun x : PhaseSample U => x.2+u*(((x.1.val+1:ℕ):ℝ)*θ i)) := by
      exact measurable_snd.add (measurable_const.mul
        ((measurable_of_countable (fun k : Fin U => ((k.val+1:ℕ):ℝ)*θ i)).comp measurable_fst))
    have mB : MeasurableSet B := measurableSet_signMarginFail hf d
    change phaseLaw ι U ((Function.eval i) ⁻¹' B) ≤ _
    rw [phaseLaw,(measurePreserving_eval (fun _ : ι => phaseAtom U) i).measure_preimage mB.nullMeasurableSet]
    rw [phaseAtom,Measure.prod_apply mB]
    refine (lintegral_mono (g:=fun _ => ENNReal.ofReal (8*d)) fun k => ?_).trans_eq (by simp)
    change uniformPhase {v : ℝ | ¬signMargin
      (v+((u:ℝ)*(((k.val+1:ℕ):ℝ)*θ i))) d} ≤ ENNReal.ofReal (8*d)
    exact uniformPhase_margin _ d pd small
  unfold sampleMarginFail
  refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum (fun i _ =>
    (measure_biUnion_finset_le _ _).trans (sum_le_sum fun u _ => step i (j+u)))).trans_eq ?_)
  have eq : (Finset.Icc (-(G:ℤ)) G).card = 2*G+1 := by rw [Int.card_Icc];omega
  simp only [sum_const,card_univ,eq,nsmul_eq_mul,mul_assoc]
