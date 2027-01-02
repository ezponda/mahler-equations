import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.BridgeDescent
import ArticleOne.I4DescensoCompare

/-!
# Theorem 10.1 (`descent`): the displayed exponent, and convergence of the values

Article I, `band.tex`. After Theorem `descent` the article gives the exponent
`C_D = 1 + (2(1+ρ)/η) (4/η)^(D-1)` with `η = κ/(8|S|)` and the parameters of `filters.tex`, where `S`
is first enlarged, if necessary, so that `|S| ≥ 2`. `shortMeasure_printed` is the estimate with this
exponent for every set of primes `S' ⊇ S` with at least two elements (`Parameters` contains
`2 ≤ |S'|`): `S' = S` when `|S| ≥ 2`, and `S' = S ∪ {q}` for any prime `q` otherwise. In the notation
of `Parameters`, `δ` is the printed `κ`.

`summable_input` is the convergence of the values `y_v` at every contracting place under the
condition on the weights (`WeightBound`), which the article states before the theorem.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Descenso NumberField Finset Filter Real Mesh PowerSeries
open scoped Classical

namespace CandidateI.BridgeDescent
noncomputable section

variable {S S' : Alphabet} {I : Type} {K : Type} [Field K] [NumberField K] {α : K}

/-- **Theorem 10.1, measure, with the displayed exponent**, over any set of at least two primes
`S' ⊇ S`. -/
theorem shortMeasure_printed [ExternalInput.Evertse] [Fintype I] [Nonempty I] {p D : ℕ} (hs : PrimeSet S') (sub : S ⊆ S')
    {ρ κ m η : ℝ} (h : Parameters S'.card D ρ κ m η) (dp : 0 < D)
    (A : Data S I) (growth : A.WeightBound p) (ne : α ≠ 0)
    (v₀ : InfinitePlace K) (lt : v₀ α < 1) {c : ℝ} (cp : 0 < c)
    (rank : ∀ᶠ t : ℝ in atTop, A.bandRank (logBand S t (t + c))) :
    ∀ᶠ H : ℝ in atTop, ∀ P : MvPolynomial I ℤ, P ≠ 0 → P.totalDegree ≤ D → heightZ P ≤ H →
      ∃ v : Place K, mag v α < 1 ∧
        exp (-(H ^ Bands.exponent η ρ D)) < observed (input A.columns) P α v := by
  have := shortMeasure hs h dp (widen A S' sub) (weightBound_widen A sub growth) ne v₀ lt cp
    (rank.mono fun t ht => bandRank_widen A sub ht)
  rwa [input_widen] at this

/-- **The series of Theorem 10.1 converge absolutely** at every contracting place, in the completion
or in any complete field that contains it with the same absolute value. -/
theorem summable_input [Fintype I] {p : ℕ} (A : Data S I) (growth : A.WeightBound p) (ne : α ≠ 0)
    (v : Place K) (lt : mag v α < 1) {E : Type} [NormedField E] [CharZero E] [CompleteSpace E]
    (φ : K →+* E) (norm : ∀ a, ‖φ a‖ = mag v a) (i : I) :
    Summable fun n => ‖termAt (φ α) (input A.columns i) n‖ := by
  have pos := mag_pos v ne
  rw [← norm] at pos lt
  obtain ⟨C, cost⟩ := inputCost A growth
  exact ((cost i).atPlace v φ norm).summable (by positivity) pos lt

end
end CandidateI.BridgeDescent
