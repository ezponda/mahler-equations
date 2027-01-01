import ArticleOne.I4ContactoAngleArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Real
open scoped ENNReal Interval
namespace I4Contacto.Angles
noncomputable section

/-- Slices in the coordinates (x+y,x-y), before the Jacobian factor. -/
def slices (a b v slope intercept : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Set.Ioo a b ∧ |z.2-v| < slope*z.1+intercept}

lemma sliceMeasure {a b v s k : ℝ} (ab : a ≤ b)
    (pos : ∀ x ∈ Set.Ioo a b, 0 ≤ s*x+k) :
    area (slices a b v s k) = ENNReal.ofReal (s*(b^2-a^2)+2*k*(b-a)) := by
  have ms : MeasurableSet (slices a b v s k) :=
    (measurable_fst measurableSet_Ioo).inter (measurableSet_lt
      (show Measurable (fun z : ℝ × ℝ => |z.2-v|) by fun_prop) ((measurable_const.mul measurable_fst).add measurable_const))
  have fiber (x : ℝ) :
      (volume : Measure ℝ) (Prod.mk x ⁻¹' slices a b v s k) =
        (Set.Ioo a b).indicator (fun x => ENNReal.ofReal (2*(s*x+k))) x := by
    by_cases h : x ∈ Set.Ioo a b
    · have eq : Prod.mk x ⁻¹' slices a b v s k = Set.Ioo (v-(s*x+k)) (v+(s*x+k)) := by
        ext y
        change (x ∈ Set.Ioo a b ∧ |y-v| < s*x+k) ↔ _
        rw [and_iff_right h,abs_lt,Set.mem_Ioo]
        constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith
      rw [eq,volume_Ioo,Set.indicator_of_mem h,show v+(s*x+k)-(v-(s*x+k))=2*(s*x+k) by ring]
    have eq : Prod.mk x ⁻¹' slices a b v s k = ∅ := by
      ext y
      change (x ∈ Set.Ioo a b ∧ _) ↔ y ∈ (∅ : Set ℝ)
      simp [h]
    rw [eq,measure_empty,Set.indicator_of_notMem h]
  rw [area,Measure.prod_apply ms]
  simp_rw [fiber]
  rw [lintegral_indicator measurableSet_Ioo]
  have cont : Continuous (fun x : ℝ => 2*(s*x+k)) := by fun_prop
  have int := cont.intervalIntegrable (μ := volume) a b
  rw [← ofReal_integral_eq_lintegral_ofReal
    (int.1.mono_set Set.Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall (fun x hx =>
      mul_nonneg (by norm_num) (pos x hx))))]
  congr 1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le ab,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((show Continuous (fun x : ℝ => s*x) by fun_prop).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

def stripSet (T : Triangle) (t : ℝ) : Set (ℝ × ℝ) := {z | Strip T t z.1 z.2}

theorem stripMeasure (T : Triangle) {t : ℝ} (pt : 0 ≤ t) (ht : t ≤ T.leg) :
    area (stripSet T t) = ENNReal.ofReal (2*T.leg*t-t^2) := by
  have e : stripSet T t = slices (T.c-t) T.c T.v 1 (T.leg-T.c) := by
    ext z
    change Strip T t z.1 z.2 ↔ _
    unfold Strip
    change _ ↔ z.1 ∈ Set.Ioo (T.c-t) T.c ∧ _
    rw [Set.mem_Ioo]
    constructor
    · rintro ⟨h,_,j,k⟩
      exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
    rintro ⟨⟨h,j⟩,k⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rw [e,sliceMeasure (by linarith) (fun _ hx => by linarith [hx.1])]
  congr 1
  ring
