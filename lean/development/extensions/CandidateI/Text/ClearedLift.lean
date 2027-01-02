import CandidateI.Thin.ConsPrinted
import ArticleOne.I4BaseLiftCleared

/-!
# Article I, Corollary 2.5: the lift with polynomial coefficients in `z`

End of the proof of Corollary 2.5 (`liftdegree`): "If a polynomial lift in `z` is desired, take a common denominator `D` of the entries of `r` with `D(α) ≠ 0`
and multiply by `(D(z)/D(α))^{deg P}`. This preserves the degree in `X` and the prescribed specialization."

`Disc.Regular embed` is the ring of the rational functions without poles in the open unit disc, and `Disc.point embed α h r = r(α)`.
-/

set_option autoImplicit false

open ArticleI MvPolynomial I4Base
open scoped Classical Polynomial

namespace CandidateI.Text.ClearedLift
noncomputable section

/-- **Corollary 2.5, polynomial lift in `z`.** Let `f` be a finite list in `𝓕`. There are rational functions `r_i` regular in the disc, and a common denominator `D`
without zeros in the disc, `D r_i = n_i`, such that the following holds at every `α` with `0 < |α| < 1` that satisfies a hypothesis of Theorem A (two exponent
directions, the Pisot-Salem condition, or polynomial right-hand sides) or that of Theorem 9.2. We have `D(α) ≠ 0`, and every nonzero polynomial `P` over `K`
with `P(f(α)) = 0` has a lift `Q ∈ K[z][X]` with
(1) `Q(z, X) = (D(z)/D(α))^{deg P} P(X + r(α) - r(z))`,
(2) `Q(α, X) = P(X)`,
(3) the degree of `Q` in `X` is that of `P`,
(4) `Q(z, f(z)) = 0`.
Uses: input (a) under the Pisot-Salem condition, input (b) for polynomial right-hand sides. -/
theorem cleared_lift [ExternalInput.Evertse] [ExternalInput.Logarithms] {I : Type} [Fintype I] (f : I → Series)
    (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (r : I → Disc.Regular embed) (D : Disc.denominators embed) (n : I → K[X]),
      (∀ i, algebraMap K[X] (Disc.Regular embed) (D : K[X]) * r i = algebraMap K[X] (Disc.Regular embed) (n i)) ∧
      ∀ (α : K) (hα : InDisc α),
        (CandidateI.Lifts.TwoDirections f ∨ (∃ e, printedMark α e) ∨ (∀ i, ∃ S, PolynomialSolution S (f i)) ∨
          CandidateI.Thin.Cons.FiniteTraceFamily f) →
        (D : K[X]).eval α ≠ 0 ∧
        ∀ P : MvPolynomial I K, P ≠ 0 → eval₂Hom embed (fun i => Disc.value embed (f i) (embed α)) P = 0 →
          ∃ Q : MvPolynomial I K[X],
            -- (1)
            MvPolynomial.map (algebraMap K[X] (Disc.Regular embed)) Q =
              C ((algebraMap K[X] (Disc.Regular embed) (D : K[X]) *
                algebraMap K (Disc.Regular embed) ((D : K[X]).eval α)⁻¹) ^ P.totalDegree) *
              aeval (fun i => X i + C (algebraMap K (Disc.Regular embed) (Disc.point embed α hα.2 (r i)) - r i)) P ∧
            -- (2)
            MvPolynomial.map (Polynomial.evalRingHom α) Q = P ∧
            -- (3)
            Q.totalDegree = P.totalDegree ∧
            -- (4)
            eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom f Q = 0 := by
  obtain ⟨J, inst, B, lifts⟩ := CandidateI.Thin.Cons.liftdegree_cases f hf
  obtain ⟨D, n, clear⟩ := Disc.commonDenominator embed B.r
  refine ⟨B.r, D, n, clear, fun α hα hyp => ⟨fun zero => ?_, fun P nz rel => ?_⟩⟩
  · refine D.property (embed α) hα.2 ?_
    rw [Polynomial.eval₂_at_apply, show (D : K[X]).eval α = 0 from zero, map_zero]
  obtain ⟨-, -, -, vanish⟩ := lifts α hα hyp P nz rel
  obtain ⟨image, spec, degree⟩ := Disc.clearLift embed B.r D n clear α hα.2 P nz
  refine ⟨Disc.clearedLift embed B.r (D : K[X]) n α hα.2 P, image, spec, degree, ?_⟩
  have compatible : (Disc.series embed).toRingHom.comp (algebraMap K[X] (Disc.Regular embed)) =
      (Polynomial.coeToPowerSeries.algHom K).toRingHom :=
    RingHom.ext fun p => by
      change Disc.series embed (algebraMap K[X] (Disc.Regular embed) p) = Polynomial.coeToPowerSeries.algHom K p
      rw [Disc.series_poly, Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
  have h := congrArg (eval₂Hom (Disc.series embed).toRingHom f) image
  rw [eval₂Hom_map_hom, compatible, map_mul, vanish, mul_zero] at h
  exact h

end
end CandidateI.Text.ClearedLift
