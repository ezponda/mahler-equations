import CandidateI.Inclusion
import CandidateI.RotDiff

/-!
# Two statements of Article I with both of their clauses

* `exponent_differences`: Proposition 8.5, the inclusion and the last sentence.
* `rotated_difference`: Lemma 16.7 (1), the difference lies in `𝓕` and satisfies an equation without `V_p`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto I4Contacto.Angles MvPolynomial
open scoped Classical

namespace CandidateI.Direct
noncomputable section

variable {S : Alphabet}

/-- **Proposition 8.5** (Exponent differences; label `diffspan`). `A i` is the symbol of `f_i`, with reduced entries `num i j / den i j`, and `f_i`
satisfies an equation `P_i(V) f_i ∈ K(z)`. `Δ` is the least common multiple of the denominators, given by its universal property and
`Δ(0) ≠ 0`. Then `supp Δ ⊂ L(P_1) + ⋯ + L(P_t)`. In particular, if that space has dimension at most two, which is condition (1) of Theorem A, then
`supp Δ` spans at most two dimensions, which is the hypothesis of Corollary 8.3. -/
theorem exponent_differences {I : Type} [Fintype I] {L : Labels} (hS : PrimeSet S)
    (A : I → L → RowRing S) (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (red : ∀ i j, IsRelPrime (den i j) (num i j))
    (h0 : ∀ i j, constantCoeff (den i j) ≠ 0)
    (P : I → MvPolynomial S K) (hP : ∀ i, P i ≠ 0)
    (rat : ∀ i, applyOp S (P i) (I4Base.Operators.action hS (A i)) ∈ rational)
    (Δ : MvPolynomial S K) (hΔ : constantCoeff Δ ≠ 0)
    (min : ∀ M, (∀ i j, den i j ∣ M) → Δ ∣ M) :
    (∀ e ∈ Δ.support, Width.vec e ∈ Width.diffSpace P) ∧
      (Module.finrank ℚ (Width.diffSpace P) ≤ 2 → BetaI.Bridge.dim Δ.support ≤ 2) :=
  ⟨(Inclusion.diffspan hS A den num eq red h0 P hP rat).2 Δ hΔ min,
    (Inclusion.dim_of_equations hS A den num eq red h0 hΔ min P hP rat).trans⟩

/-- **Lemma 16.7 (1)** (Rotated differences; label `rotdiff`), for any alphabet of primes, any weights `w` and any admissible right-hand side: if
`F(0) = 0` and `(1 - ∑_s w_s V_s)^a F` is an admissible right-hand side, `p ∈ S` and `η^{p^e} = 1`, then
`D(z) = (θ^k F)(ηz) - (θ^k F)(z)` lies in `𝓕` and satisfies an equation `N(V) D = R` in which `N` has constant term `1` and does not contain
the variable of `p`. In the article `S = {2, 3, 5}`, `w = 1` and the right-hand side is `z/(1 - z)`. -/
theorem rotated_difference (hS : PrimeSet S) (p : S) (w : S → K) (a k e : ℕ) {η : K}
    (hη : η ^ (p.val ^ e) = 1) {F : Series} (hz : PowerSeries.constantCoeff F = 0)
    (hF : AllowedRHS (applyOp S ((1 - ∑ s, C (w s) * X s) ^ a) F)) :
    SolutionOn S (PowerSeries.rescale η (euler k F) - euler k F) ∧
      ∃ N : MvPolynomial S K, constantCoeff N = 1 ∧ (∀ m ∈ N.support, m p = 0) ∧
        AllowedRHS (applyOp S N (PowerSeries.rescale η (euler k F) - euler k F)) :=
  ⟨RotDiff.rotdiff_solution hS p w a k e hη hz hF, RotDiff.rotdiff hS p w a k e hη hz hF⟩

end
end CandidateI.Direct
