import ArticleOne.I4ContactoAngleFree
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Real Finset
open scoped Classical ENNReal
namespace I4Contacto.Angles
noncomputable section

def cell (a t z b : ℝ) : Set (ℝ × ℝ) :=
  {u | u.1 ∈ Set.Icc a (a+t) ∧ u.1+u.2 ∈ Set.Icc (z-b/2) (z+b/2)}

def area := (volume : Measure ℝ).prod (volume : Measure ℝ)

lemma cellArea (a t z b : ℝ) :
    area (cell a t z b) = ENNReal.ofReal b * ENNReal.ofReal t := by
  have ms : MeasurableSet (cell a t z b) :=
    (measurable_fst measurableSet_Icc).inter ((measurable_fst.add measurable_snd) measurableSet_Icc)
  have e (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' cell a t z b) =
      (Set.Icc a (a+t)).indicator (fun _ => ENNReal.ofReal b) x := by
    by_cases h : x ∈ Set.Icc a (a+t)
    · have eq : Prod.mk x ⁻¹' cell a t z b = Set.Icc (z-b/2-x) (z+b/2-x) := by
        ext y
        simp only [Set.mem_preimage,cell,Set.mem_ofPred_eq,h,true_and]
        simp only [Set.mem_Icc]
        constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
      rw [eq,volume_Icc,Set.indicator_of_mem h,show z+b/2-x-(z-b/2-x)=b by ring]
    have eq : Prod.mk x ⁻¹' cell a t z b = ∅ := by
      ext y
      simp only [Set.mem_preimage,cell,Set.mem_ofPred_eq,h,false_and,Set.notMem_empty]
    rw [eq,measure_empty,Set.indicator_of_notMem h]
  rw [area,Measure.prod_apply ms]
  simp_rw [e]
  rw [lintegral_indicator_const measurableSet_Icc,volume_Icc,add_sub_cancel_left]

theorem areaCount {α : Type} (s : Finset α) (a z : α → ℝ) {t b : ℝ}
    (pt : 0 ≤ t) (pb : 0 ≤ b) (F : Set (ℝ × ℝ))
    (cover : ∀ u ∈ F, ∃ i ∈ s, u ∈ cell (a i) t (z i) b) :
    area F ≤ ENNReal.ofReal (s.card*(b*t)) := by
  have sub : F ⊆ ⋃ i ∈ s, cell (a i) t (z i) b :=
    fun u hu => by obtain ⟨i,h,m⟩ := cover u hu; exact Set.mem_iUnion₂.mpr ⟨i,h,m⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le s _).trans ?_)
  simp only [cellArea,sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_mul pb,ENNReal.ofReal_natCast,le_refl]
