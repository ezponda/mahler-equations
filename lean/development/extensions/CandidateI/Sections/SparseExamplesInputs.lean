import CandidateI.Sections.SparseExamples
import MahlerEquations.ArticleI.PublishedInputs
import trust.CutLib

/-!
# Article I, the example after Theorem 14.1: transcendence, from input (b)

* `pascal_value_of_logarithmBound`: for every nonempty finite set `S` of primes and `α ∈ K` with `0 < |α| < 1` the value
  `G_S(α) = ∑_a (∑ a)!/∏ a_p! α^{s(a)}` is transcendental, with the public statement of input (b), `LogarithmBound` of
  `MahlerEquations/ArticleI/PublishedInputs.lean`, as its only hypothesis.
The `run_meta` block fails unless its closure avoids the Matveev development and the subspace provider.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base Finset
open CandidateI.PascalMultinomial
open scoped Classical

namespace CandidateI.Sections

variable {S : Alphabet}

/-- **After Theorem 14.1**: "Thus the theorem gives the transcendence of `G_{2,3,5}(2/3)`", for every nonempty `S` and
every `α ∈ K` with `0 < |α| < 1`. Uses: input (b), as the hypothesis `b`. Difference: more general than the print. -/
theorem pascal_value_of_logarithmBound (b : MahlerEquations.ArticleI.LogarithmBound) (hs : PrimeSet S)
    (ne : S.Nonempty) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    (Summable fun a : S →₀ ℕ => ‖(Nat.multinomial univ a : ℂ) * embed α ^ index S a‖) ∧
    Transcendental K (∑' a : S →₀ ℕ, (Nat.multinomial univ a : ℂ) * embed α ^ index S a) := by
  have den1 : ((1 - ∑ p : S, (MvPolynomial.X p : MvPolynomial S K) : MvPolynomial S K) : RowRing S) *
      multinomialSeries S = 1 := by rw [← den_eq, den_mul_multinomial]
  obtain ⟨reg, cl⟩ := pascal_class ne den1
  obtain ⟨sum, rank, -⟩ := MahlerEquations.ArticleI.polynomial_seed_values_of_logarithms b hs
    (fun _ : Unit => multinomialSeries S) (fun _ => reg) (fun _ => 0) α nz lt
  have co (a : S →₀ ℕ) : embed (MvPowerSeries.coeff a (multinomialSeries S)) * embed α ^ index S a =
      (Nat.multinomial univ a : ℂ) * embed α ^ index S a := by
    rw [coeff_multinomialSeries, map_natCast]
  refine ⟨by simpa only [co] using sum (), fun alg => ?_⟩
  have r1 : Module.finrank K (Submodule.span K
      (Set.range fun _ : Unit => (Operators.polynomialRows S).mkQ (multinomialSeries S))) = 1 := by
    rw [Set.range_const]
    exact finrank_span_singleton cl
  rw [r1] at rank
  have isAlg : Algebra.IsAlgebraic K (IntermediateField.adjoin K (Set.range fun _ : Unit => embed 0 +
      ∑' a : S →₀ ℕ, embed (MvPowerSeries.coeff a (multinomialSeries S)) * embed α ^ index S a)) := by
    refine IntermediateField.isAlgebraic_adjoin fun x hx => ?_
    obtain ⟨_, rfl⟩ := hx
    simp only [co, map_zero, zero_add]
    exact alg.isIntegral
  have := (_root_.trdeg_eq_zero_iff.mpr isAlg).symm.trans rank
  norm_num at this

end CandidateI.Sections

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let provider : List Name := [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic]
  let mods : List Name := [`P, `Q, `Statements.EffectiveSubspaceProved]
  let size ← checkUnion #[``CandidateI.Sections.pascal_value_of_logarithmBound]
    (provider ++ [`Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]) (mods ++ [`Matveev])
  logInfo m!"After Theorem 14.1: closure free of the provider and of Matveev (union {size})"
