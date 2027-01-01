import Core.Return184
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
noncomputable section
namespace II185
abbrev Fr := FractionRing (PowerSeries ℂ)
def inc := algebraMap (PowerSeries ℂ) Fr
def base : IntermediateField ℂ Fr := IntermediateField.adjoin ℂ {inc PowerSeries.X}

theorem rationalAI {ι : Type} (f : ι → PowerSeries ℂ)
    (h : AlgebraicIndependent ℂ (fun u : Option ι => u.elim PowerSeries.X f)) :
    AlgebraicIndependent base (fun i => inc (f i)) := by
  let e : ι ⊕ Unit → Option ι := Sum.elim some (fun _ => none)
  have he : Function.Injective e := by
    rintro (a|a) (b|b) <;> simp [e]
  let g := IsScalarTower.toAlgHom ℂ (PowerSeries ℂ) Fr
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have comb : AlgebraicIndependent ℂ (Sum.elim (fun i => inc (f i))
      (fun _ : Unit => inc PowerSeries.X)) := by
    have H := (h.comp e he).map' hg
    convert H using 1
    funext i
    cases i <;> rfl
  have H := (AlgebraicIndependent.sumElim_iff.mp comb).2
  rw [Set.range_const] at H
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr H
end II185
