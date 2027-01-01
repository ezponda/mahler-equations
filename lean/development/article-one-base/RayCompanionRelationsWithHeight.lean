import RayCertifiedStableTransport

/-! A single choice of rational cocycle provides the stable relations
and the arithmetic clearing. The heights are fixed before the
schedule and stable relation class are selected. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem reciprocalCompanionOrbitRelationsWithHeight
    (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (g : ∀ i, J i → Series) (sys : ∀ i, RegularRaySystem (q i) (g i))
    (b : ℕ) (hb : 2 ≤ b) :
    let α : K := 1/(b:K)
    let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
    letI : ∀ i, DecidableEq (T i) := fun _ => Classical.decEq _
    let U (i : I) := Option (T i)
    let Frac := FractionRing (MvPolynomial I K)
    ∃ (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α)) (y : ∀ i, ℕ → U i → ℂ),
      (∀ i t, y i t none = 1) ∧
      (∀ i t, Values (fun j : T i => V (q i ^ j.2.val) (g i j.1))
        (α^(q i ^ t)) (fun j => y i t (some j))) ∧
      (∀ i s n, y i (s i) = ((M i n).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s)).mulVec
        (y i (s i+n))) ∧
      (∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
        rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e) ∧
      (∃ (B : ∀ i, Matrix (U i) (U i) (RayOrbitRing q α)) (r : ∀ i, ℕ → T i → K),
        (∀ i, M i = rayRegularOrbitIterate q α i (B i)) ∧
        (∀ i t j, HasSum (term ((sys i).forcing j) (embed (α^(q i^t)))) (embed (r i t j))) ∧
        ∀ i s, (B i).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
          (homogeneousRayMatrix (sys i).matrix (r i (s i))).map embed) ∧
      (∃ (F : IntermediateField ℚ K) (_ : FiniteDimensional ℚ F)
        (P : (I → ℕ) → Matrix (Sigma U) (Sigma U) F) (Q : ℝ) (clear : (I → ℕ) → F),
        (∀ k, (P k).map (embed.comp F.subtype) = rayEvaluatedBlockTrajectory M k) ∧
        (∀ k, RayWeightPreserving (rayBlockWeight (J := U)) (P k)) ∧ 1 ≤ Q ∧
        ∀ k, clear k ≠ 0 ∧ IsIntegral ℤ (clear k) ∧
          (∀ u v, IsIntegral ℤ (clear k * P k u v)) ∧
          ∀ T : ℕ, (∀ i, q i ^ k i ≤ T) →
            ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (clear k)‖ ≤ Q^T ∧
              ∀ u v, ‖σ (clear k * P k u v)‖ ≤ Q^T) ∧
      ∃ (k : I → ℕ → ℕ) (E : ℕ),
        (∀ t i, 0 < k i t) ∧ (∀ i, Monotone (k i)) ∧
        (∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E) ∧
        (∀ a : I → ℚ, (∑ i, (a i : ℝ) / Real.log (q i : ℝ)) = 0 →
          ∀ t, (∑ i, a i * (k i t : ℚ)) = 0) ∧
        let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (fun i => k i t)
        let rows (t : ℕ) (ij : Sigma U × Sigma U) :=
          rayEvaluatedBlockTrajectory M (fun i => k i t) ij.1 ij.2
        ∃ (Z : Set ℕ) (C : Matrix (Sigma U) (Sigma U) (AlgebraicClosure Frac)),
          RayPiecewiseSyndetic Z ∧ C.det ≠ 0 ∧
          (∀ Y ⊆ Z, RayPiecewiseSyndetic Y → orbitRelationIdeal coeff rows Y = orbitRelationIdeal coeff rows Z) ∧
          (∀ P ∈ orbitRelationIdeal coeff rows Z,
            MvPolynomial.aeval (fun ij => C ij.1 ij.2) (MvPolynomial.map (rayOrbitToFraction q α) P) = 0) ∧
          ∃ W ⊆ Z, RayPiecewiseSyndetic W ∧
            ∀ t ∈ W, ∀ u ∈ W, t ≤ u →
              let d (i : I) := k i u - k i t
              let a : RayOrbitRing q α →+* AlgebraicClosure Frac :=
                (algebraMap Frac (AlgebraicClosure Frac)).comp (rayOrbitToFraction q α)
              ∀ P ∈ orbitRelationIdeal coeff rows Z,
                MvPolynomial.eval₂Hom (a.comp (rayAdvanceRegular q d α))
                  (fun ij => (C * (rayRegularBlockMatrix M d).map a) ij.1 ij.2) P = 0 := by
  let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
  let : ∀ i, DecidableEq (T i) := fun _ => Classical.decEq _
  let x (i : I) (j : T i) := V (q i ^ j.2.val) (g i j.1)
  obtain ⟨M, y, ones, vals, step, zero, compose, nonzero, forcing, arithmetic⟩ :=
    rayCertifiedReciprocalCocycles q hq b hb x (fun i => (sys i).forcing) (fun i => (sys i).matrix)
      (fun i => (sys i).invertible) (fun i => (sys i).absolutelyConvergent)
      (fun i => (sys i).rationalSeries) (fun i => (sys i).allowed) (fun i => (sys i).seriesEquation)
  refine ⟨M, y, ones, vals, step, compose, forcing, arithmetic, ?_⟩
  exact reciprocalOrbitRelationsOfCocycle subspace q hq independent b hb M zero compose nonzero

end ArticleI.Manuscript
