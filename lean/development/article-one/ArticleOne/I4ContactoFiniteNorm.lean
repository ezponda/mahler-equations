import ArticleOne.I4ContactoNormPower
import ArticleOne.I4ContactoAffinePlace
import Mathlib.NumberTheory.NumberField.ProductFormula
open ArticleI NumberField Real
open scoped Classical
namespace I4Contacto
noncomputable section

variable {E : Type} [Field E] [NumberField E]

theorem finitePlaceNatBounds (v : FinitePlace E) (m : ℕ) :
    v (m:E) ≤ 1 ∧ (0 < m → ((m:ℝ)^Module.finrank ℚ E)⁻¹ ≤ v (m:E)) := by
  have up (w : FinitePlace E) : w (m:E) ≤ 1 :=
    (show IsNonarchimedean (fun x : E => w x) from w.add_le).apply_natCast_le_one
      (by simp) (map_one w) (n:=m)
  refine ⟨up v,fun hm => ?_⟩
  have nz : (m:E) ≠ 0 := by exact_mod_cast hm.ne'
  let g (w : FinitePlace E) := if w = v then v (m:E) else 1
  have supp : Function.mulSupport g ⊆ {v} := by
    intro w hw
    by_contra hn
    have ne : w ≠ v := hn
    exact hw (ite_eq_right ne)
  have bound := finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport nz) (fun w => apply_nonneg w _)
    ((Set.finite_singleton v).subset supp) (g:=g) (fun w => by
      by_cases hw : w = v
      · simp [g,hw]
      · simpa [g,hw] using up w)
  rw [finprod_eq_single g v (fun _ hw => ite_eq_right hw)] at bound
  change _ ≤ (if v = v then v (m:E) else 1) at bound
  rw [ite_eq_left rfl,FinitePlace.prod_eq_inv_abs_norm nz] at bound
  have eq : Algebra.norm ℚ (m:E) = (m:ℚ)^Module.finrank ℚ E := by
    rw [← Algebra.norm_algebraMap]
    simp
  rw [eq,Rat.cast_inv,Rat.cast_abs,Rat.cast_pow,Rat.cast_natCast,abs_of_nonneg (by positivity)] at bound
  exact bound

theorem evaluationNormNat (v : FinitePlace E) (m : ℕ) :
    ‖(m:I4Descenso.evaluationField (.inr v))‖ = v (m:E) := by
  have h := I4Descenso.norm_evaluationInclusion (.inr v) (I4Descenso.completionEmbedding (.inr v) (m:E))
  rw [I4Descenso.norm_completionEmbedding,map_natCast,map_natCast] at h
  exact h

theorem finiteEvaluationUltra (v : FinitePlace E) :
    IsNonarchimedean (norm : I4Descenso.evaluationField (.inr v) → ℝ) := by
  let : IsUltrametricDist (I4Descenso.evaluationField (.inr v)) :=
    isUltrametricDist_iff_forall_norm_natCast_le_one.mpr fun m => by
      rw [evaluationNormNat]
      exact (finitePlaceNatBounds v m).1
  exact IsUltrametricDist.isNonarchimedean_norm

theorem finitePowerPos : 0 < (Module.finrank ℚ E : ℝ) := by
  exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E)

def finitePowerAbs (v : FinitePlace E) : AbsoluteValue (I4Descenso.evaluationField (.inr v)) ℝ :=
  normPower ((Module.finrank ℚ E : ℝ)⁻¹) (inv_pos.mpr finitePowerPos) (finiteEvaluationUltra v)

instance finitePowerComplete (v : FinitePlace E) : CompleteSpace (WithAbs (finitePowerAbs v)) :=
  normPowerComplete _ _ _

def finitePowerEmbedding (v : FinitePlace E) (φ : K →+* I4Descenso.evaluationField (.inr v)) :
    K →+* WithAbs (finitePowerAbs v) :=
  (WithAbs.equiv _).symm.toRingHom.comp φ

theorem finitePowerContracting (v : FinitePlace E) (φ : K →+* I4Descenso.evaluationField (.inr v))
    {α : K} (lt : ‖φ α‖ < 1) : ‖finitePowerEmbedding v φ α‖ < 1 := by
  change ‖φ α‖^((Module.finrank ℚ E : ℝ)⁻¹) < 1
  exact rpow_lt_one (norm_nonneg _) lt (inv_pos.mpr finitePowerPos)

def finitePowerExtension (v : FinitePlace E) (φ : K →+* I4Descenso.evaluationField (.inr v))
    (L : IntermediateField ℚ K) [NumberField L] : Extension (finitePowerEmbedding v φ) L 0 :=
  Extension.nonarchimedean _ L
    (fun a ha => by
      change ‖φ a‖^((Module.finrank ℚ E : ℝ)⁻¹) ≤ 1
      exact rpow_le_one (norm_nonneg _) (norm_le_one_of_integral φ (finiteEvaluationUltra v) a ha)
        (inv_nonneg.mpr finitePowerPos.le))
    (fun m hm => by
      have p := finitePowerPos (E:=E)
      have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
      change (m:ℝ)⁻¹ ≤ ‖(m:I4Descenso.evaluationField (.inr v))‖^((Module.finrank ℚ E : ℝ)⁻¹)
      rw [evaluationNormNat]
      have h := rpow_le_rpow (inv_nonneg.mpr (pow_nonneg hm'.le _))
        ((finitePlaceNatBounds v m).2 hm) (inv_nonneg.mpr p.le)
      rw [← inv_pow,← rpow_natCast,← rpow_mul (inv_nonneg.mpr hm'.le),mul_inv_cancel₀ p.ne',rpow_one] at h
      exact h)
