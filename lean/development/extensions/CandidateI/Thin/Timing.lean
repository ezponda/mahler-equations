import CandidateI.Thin.PhaseScale
import CandidateI.Nested

/-!
# From the nested scales to (NR)

Article I-R9, proof of Theorem `thin`(c) (`paper/thin.tex`, Section `thinnest`). A bad row of
`CandidateI.Nested.BadRow` with parameter `3σ` at time `t` is exactly a violation of (NR) at
`H = e^t` in the form used by `CandidateI.Thin.box`. So the times without bad rows produced by
`CandidateI.Scales.timing` (Lemma `thintiming`(i)) and `CandidateI.Nested.persist`
(Lemma `thintiming`(ii)) are scales at which the box of Lemma `thinphase` is available, with
`σ` equal to one third of the parameter of the lemma.
-/

set_option autoImplicit false

namespace CandidateI.Thin

open Real

/-- No bad row with parameter `3σ` at time `t` is (NR) at `H = e^t`. -/
theorem nr_of_noBad {m : ℕ} (D : Fin m → ℝ → ℕ) {σ t : ℝ}
    (h : ∀ x, ¬ Nested.BadRow D (3 * σ) t x) :
    ∀ x : Fin m → ℤ, (∀ i, (D i t : ℤ) ∣ x i) → (∀ i, |(x i : ℝ)| ≤ (exp t) ^ (1 + 3 * σ)) →
      (∑ i, x i) ≠ 0 → (exp t) ^ (3 * σ) < |((∑ i, x i : ℤ) : ℝ)| := by
  intro x hd hb hs
  by_contra hle
  push Not at hle
  apply h x
  refine ⟨hd, fun i => ?_, ?_, ?_⟩
  · have := hb i
    rwa [← Real.exp_mul, mul_comm] at this
  · exact abs_pos.mpr (Int.cast_ne_zero.mpr hs)
  · rwa [← Real.exp_mul, mul_comm] at hle

end CandidateI.Thin
