import AppendixA.Statements
import MahlerII.Mult.LogBound

/-!
# Run 152 · the logarithmic form of Theorem A.1 follows from the explicit bound

mult.tex 56–59 states, uniformly in the dimension,
`log(2 + ord) ≪ n⁴ (log D + log q + n log Δ + n² log(2n))` with an absolute constant.
Here it is derived from `MultiplicityEstimate` (mult.tex 50–55) by arithmetic only, with the
absolute constant `42`, through the inherited `MahlerII.Mult.poly_of_explicit`
(Lean-II-R6, run 096; clean copy of run 101). No geometric input is used.
-/

namespace A152

open MahlerII.Mult

universe u

/-- The bound of `MultiplicityEstimate`, written with the inherited constants. -/
theorem bound_eq (t q Δ D : ℕ) :
    D * ((t + 1) * (D * (q * Δ ^ (t + 1)) ^ 2 *
        (2 * (t + 1).factorial * (8 * (t + 1) ^ 2) ^ ((t + 1) * (t + 1 + 1))) ^ 2) ^ ((t + 1) ^ 2))
        ^ (2 * (t + 1) ^ 2) =
      D * ((t + 1) * MahlerII.Mult.C0c (t + 1) q Δ D ^ ((t + 1) ^ 2)) ^ (2 * (t + 1) ^ 2) := by
  simp only [MahlerII.Mult.C0c, MahlerII.Mult.Lc, MahlerII.Mult.Kst, MahlerII.Mult.cst]

/-- **mult.tex 56–59 from mult.tex 50–55.** The explicit bound for all algebraically closed
fields of one universe gives the logarithmic bound with the absolute constant `42`. -/
theorem log_of_explicit
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E], @MultiplicityEstimate E _ _) :
    MultiplicityEstimateLog.{u} := by
  refine ⟨42, ?_⟩
  intro E _ _ q t D Δ y d num hq hqE ht hD hΔ hind hsys P hP hPD
  obtain ⟨w, hw, hc⟩ := h E q t D Δ y d num hq hqE ht hD hΔ hind hsys P hP hPD
  set ν := (germ y P).order.toNat with hνdef
  have hν : ν ≤ w := ENat.toNat_le_of_le_natCast (PowerSeries.order_le w hc)
  have hb : ν ≤ D * ((t + 1) * MahlerII.Mult.C0c (t + 1) q Δ D ^ ((t + 1) ^ 2)) ^ (2 * (t + 1) ^ 2) :=
    hν.trans (hw.trans (bound_eq t q Δ D).le)
  have hp := poly_of_explicit (t + 1) q Δ D ν (by omega) hq hΔ hD hb
  have h' : (2 + ν : ℝ) ≤ ((Lam (t + 1) q Δ D : ℕ) : ℝ) ^ (42 * (t + 1) ^ 4) := by
    exact_mod_cast (by omega : 2 + ν ≤ Lam (t + 1) q Δ D ^ (42 * (t + 1) ^ 4))
  have hpos : (0 : ℝ) < 2 + ν := by positivity
  calc Real.log (2 + (ν : ℝ)) ≤ Real.log (((Lam (t + 1) q Δ D : ℕ) : ℝ) ^ (42 * (t + 1) ^ 4)) :=
        Real.log_le_log hpos h'
    _ = (42 * (t + 1) ^ 4 : ℕ) * Real.log ((Lam (t + 1) q Δ D : ℕ) : ℝ) := Real.log_pow _ _
    _ = _ := by
        have hD0 : (D : ℝ) ≠ 0 := by positivity
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        have hΔ0 : (Δ : ℝ) ≠ 0 := by positivity
        have h20 : (2 * ((t + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        simp only [Lam]
        push_cast
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_pow]
        push_cast; ring

end A152
