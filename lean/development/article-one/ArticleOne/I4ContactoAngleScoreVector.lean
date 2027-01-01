import ArticleOne.I4ContactoAngleScoreLaw
import ArticleOne.I4ContactoAngleScorePeriodic
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def scoreBit (x : ℝ) : Bool := decide (signPhase x = 1)

def bitSign (b : Bool) : ℤ := if b then 1 else -1

theorem bitSign_scoreBit (x : ℝ) : bitSign (scoreBit x) = signPhase x := by
  rcases signPhase_values x with h|h <;> simp [bitSign,scoreBit,h]

theorem measurable_scoreBit : Measurable scoreBit := by
  exact (measurable_of_countable (fun k : ℤ => decide (k = 1))).comp measurable_signPhase

theorem uniformPhase_bit (a : ℝ) (b : Bool) :
    uniformPhase {x | scoreBit (x+a) = b} = 1/2 := by
  cases b with
  | true =>
    have e : {x | scoreBit (x+a) = true} = {x | signPhase (x+a) = 1} := by
      ext x
      simp [scoreBit]
    rw [e,uniformPhase_sign_one]
  | false =>
    let V : Set ℝ := {x | scoreBit (x+a) = true}
    have e : {x | scoreBit (x+a) = false} = Vᶜ := by
      ext x
      simp [V]
    have h : uniformPhase V = 1/2 := by
      have eq : V = {x | signPhase (x+a) = 1} := by ext x; simp [V,scoreBit]
      rw [eq,uniformPhase_sign_one]
    have mv : MeasurableSet V := (measurable_scoreBit.comp (measurable_id.add measurable_const))
      (measurableSet_singleton true)
    rw [e,measure_compl mv (measure_ne_top _ _),measure_univ,h]
    norm_num

def sampleCoordinate {U : ℕ} (a : Fin U → ℝ) (x : PhaseSample U) :=
  scoreBit (x.2+a x.1)

theorem measurable_sampleCoordinate {U : ℕ} (a : Fin U → ℝ) :
    Measurable (sampleCoordinate a) := measurable_scoreBit.comp
  (measurable_snd.add ((measurable_of_countable a).comp measurable_fst))

theorem phaseAtom_bit {U : ℕ} (pU : 0 < U) (a : Fin U → ℝ) (b : Bool) :
    phaseAtom U {x | sampleCoordinate a x = b} = 1/2 := by
  let : IsProbabilityMeasure (uniformMultiplier U) := uniformMultiplier_probability pU
  have m : MeasurableSet {x | sampleCoordinate a x = b} :=
    measurable_sampleCoordinate a (measurableSet_singleton b)
  rw [phaseAtom,Measure.prod_apply m]
  have e (k : Fin U) :
      uniformPhase ((Prod.mk k) ⁻¹' {x | sampleCoordinate a x = b}) = 1/2 :=
    uniformPhase_bit (a k) b
  simp only [e,lintegral_const,measure_univ,mul_one]

theorem phaseLaw_bitVector {ι : Type} [Fintype ι] {U : ℕ} (pU : 0 < U)
    (a : ι → Fin U → ℝ) (b : ι → Bool) :
    phaseLaw ι U {ω | (fun i => sampleCoordinate (a i) (ω i)) = b} =
      (1/2:ENNReal)^Fintype.card ι := by
  let : IsProbabilityMeasure (uniformMultiplier U) := uniformMultiplier_probability pU
  have : IsProbabilityMeasure (phaseAtom U) := by unfold phaseAtom; infer_instance
  let V (i : ι) := {x | sampleCoordinate (a i) x = b i}
  have e : {ω | (fun i => sampleCoordinate (a i) (ω i)) = b} = Set.univ.pi V := by
    ext x
    simp [V,funext_iff]
  rw [e,phaseLaw,Measure.pi_pi]
  simp only [V,phaseAtom_bit pU,prod_const,card_univ]

theorem phaseLaw_bitEvent {ι : Type} [Fintype ι] {U : ℕ} (pU : 0 < U)
    (a : ι → Fin U → ℝ) (V : Finset (ι → Bool)) :
    phaseLaw ι U {ω | (fun i => sampleCoordinate (a i) (ω i)) ∈ V} =
      (V.card:ENNReal)*(1/2:ENNReal)^Fintype.card ι := by
  let F (b : ι → Bool) : Set (ι → PhaseSample U) :=
    {ω | (fun i => sampleCoordinate (a i) (ω i)) = b}
  have e : {ω | (fun i => sampleCoordinate (a i) (ω i)) ∈ V} = ⋃ b ∈ V, F b := by
    ext ω
    simp [F,Set.mem_iUnion,eq_comm]
  have dis : (V : Set (ι → Bool)).PairwiseDisjoint F := by
    intro b hb c hc ne
    exact disjoint_left.mpr (fun x hx hy => ne (hx.symm.trans hy))
  have m (b : ι → Bool) : MeasurableSet (F b) := by
    have mm : Measurable (fun ω : ι → PhaseSample U => fun i => sampleCoordinate (a i) (ω i)) :=
      Measurable.of_eval fun i => (measurable_sampleCoordinate (a i)).comp (measurable_pi_apply i)
    exact mm (measurableSet_singleton b)
  rw [e,measure_biUnion_finset dis (fun b _ => m b)]
  simp only [F,phaseLaw_bitVector pU,sum_const,nsmul_eq_mul]
