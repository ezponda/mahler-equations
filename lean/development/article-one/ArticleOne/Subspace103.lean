import ArticleOne.I4DescensoEv
open ArticleI ArticleI.Manuscript
namespace Check103
theorem published : PublishedEffectiveSubspaceTheorem := w546447.w765667
theorem rational : RationalPadicSubspaceTheorem :=
  rationalPadicSubspaceOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace
      (normalizedOfEffectiveRationalPrimePlaces (overRationalsOfPublishedEffectiveSubspace
        published)))
theorem minimal (S : Alphabet) (hs : PrimeSet S) (M : ℕ)
    (γ ε : ℝ) (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ {I : Type} [DecidableEq I] (y : I → ℤ) (T : Finset I),
      T.card ≤ M → (∀ i ∈ T, y i ≠ 0) → MinimalZeroBlock y T →
      ((∏ i ∈ T, outsideBandMass S (y i).natAbs : ℕ) : ℝ) ≤ L^γ →
      ∀ i ∈ T, ∀ j ∈ T, (bandRatioHeight (y i) (y j) : ℝ) ≤ L^(γ+ε) := by
  filter_upwards [windowUniformBlockRatios S M
    (fun n _ => primitiveBandFinitenessOfSubspace rational S hs n) γ ε hg he] with L h
  intro I _ y T
  exact h y T
end Check103
