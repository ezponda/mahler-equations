import ArticleOne.I4DescensoPlaceSpecialization
import CandidateI.MovedPoints

/-!
# Convergence of the values in Corollaries 16.8 and 16.9 of Article I

In these corollaries the values are written as sums, `values51`. This file states that the sums converge
absolutely at every contracting point of every evaluation field, so that `values51` is the value of the series.

* `value_absolute`: the series `θ^{k_i} F_{a_i}`.
* `combination_absolute`: their linear combinations `f = ∑_i c_i θ^{k_i} F_{a_i}`.

Both use the growth bounds of the coefficients (`I4Contacto.hasValues51`, `I4Descenso.Specialization.operatorConverges`)
and neither input (a) nor input (b).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial Finset I4Contacto NumberField
open scoped Classical

namespace CandidateI.Orbits.MovedValues
noncomputable section

variable {S : Alphabet} {E : Type} [Field E] [NumberField E] (v : I4Descenso.Place E)
  (φ : K →+* I4Descenso.evaluationField v) {β : K}

/-- The sum of a series that satisfies an equation over `S` converges absolutely at a contracting point. -/
theorem solution_absolute (hs : PrimeSet S) {ι : Type} [Fintype ι] {f : ι → Series}
    (sol : ∀ i, SolutionOn S (f i)) (lt : ‖φ β‖ < 1) (i : ι) :
    Absolute φ (φ β) (f i) (values51 φ β f i) :=
  ⟨hasValues51 hs sol φ lt i, I4Descenso.Specialization.operatorConverges φ ⟨S, sol i⟩ _ lt⟩

theorem allowed {n : ℕ} {G : Series} (h : applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ n) G = RotDiffTwo.geom) :
    AllowedRHS (applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ n) G) := by
  rw [h]
  exact CandidateI.RotDiff.allowed_geom

variable (hs : PrimeSet S) {ι : Type} [Fintype ι] (a k : ι → ℕ) (F : ι → Series)
  (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
  (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
include hs hz hF

/-- The values `(θ^{k_i} F_{a_i})(β)` of Corollary 16.9 are absolutely convergent sums. -/
theorem value_absolute (lt : ‖φ β‖ < 1) (i : ι) :
    Absolute φ (φ β) (euler (k i) (F i)) (values51 φ β (fun i => euler (k i) (F i)) i) :=
  solution_absolute v φ hs (fun i => MovedPoints.solution_euler hs (fun _ => 1) (a i) (k i) (hz i)
    (allowed (hF i))) lt i

/-- The value `f(β)` of Corollary 16.8, `f = ∑_i c_i θ^{k_i} F_{a_i}`, is an absolutely convergent sum. -/
theorem combination_absolute (c : ι → K) (lt : ‖φ β‖ < 1) :
    Absolute φ (φ β) (Moved.comb c k F) (values51 φ β (fun _ : Unit => Moved.comb c k F) ()) :=
  solution_absolute v φ hs (fun _ : Unit => MovedPoints.solution_comb hs (fun _ => 1) a k c F hz
    fun i => allowed (hF i)) lt ()

end
end CandidateI.Orbits.MovedValues
