import ArticleOne.I4ContactoHouse
import ArticleOne.I4DescensoAllPlaces
import Mathlib.Algebra.Algebra.Hom.Rat
open ArticleI NumberField
namespace I4Contacto.Extension
noncomputable section

def complex (φ : K →+* ℂ) (L : IntermediateField ℚ K) [NumberField L] :
    Extension φ L 1 where
  σ := (φ.comp L.val.toRingHom).toRatAlgHom
  arch _ _ := rfl
  finite h := by norm_num at h
  integers h := by norm_num at h

def nonarchimedean {F : Type*} [NormedField F] (φ : K →+* F)
    (L : IntermediateField ℚ K) [NumberField L]
    (integral : ∀ a : K, IsIntegral ℤ a → ‖φ a‖ ≤ 1)
    (integer : ∀ m : ℕ, 0 < m → (m:ℝ)⁻¹ ≤ ‖(m:F)‖) : Extension φ L 0 where
  σ := IsAlgClosed.lift
  arch h := by norm_num at h
  finite _ := integral
  integers _ := integer

theorem finiteObstruction {F : Type*} [NormedField F] (φ : K →+* F)
    (L : IntermediateField ℚ K) [NumberField L] {m : ℕ} (hm : 0 < m)
    (small : ‖(m:F)‖ < (m:ℝ)⁻¹) : ¬ Nonempty (Extension φ L 0) := by
  rintro ⟨ext⟩
  exact (not_lt_of_ge (ext.integers rfl m hm)) small

theorem finiteObstructionAtPlace {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
    (j : E →+* K) (φ : K →+* I4Descenso.evaluationField (.inr v))
    (restriction : φ.comp j =
      (I4Descenso.evaluationInclusion (.inr v)).comp (I4Descenso.completionEmbedding (.inr v)))
    (L : IntermediateField ℚ K) [NumberField L] {m : ℕ} (hm : 0 < m)
    (small : v (m:E) < (m:ℝ)⁻¹) : ¬ Nonempty (Extension φ L 0) := by
  apply finiteObstruction φ L hm
  have eq := I4Descenso.norm_evaluationPoint (I4Descenso.defaultPlaceRealization (K₀:=E))
    restriction (m:E)
  rw [map_natCast,map_natCast] at eq
  exact eq.trans_lt small
