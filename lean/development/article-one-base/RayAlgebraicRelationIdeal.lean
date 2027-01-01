import ReciprocalRaySchedule

/-! The stable relation ideal over the article's prescribed
algebraic coefficient field. Evaluation uses the fixed complex embedding. -/
namespace ArticleI.Manuscript
open Filter

theorem scalarAlgebraicPolynomialEventuallyNonzero (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℝ) (bp : 0 < b) (bl : b < 1) (D : MvPolynomial I K) (hn : D ≠ 0) :
    ∀ᶠ t : ℕ in atTop, MvPolynomial.eval₂ embed (fun i => (b : ℂ) ^ (q i ^ k i t)) D ≠ 0 := by
  have mapped : MvPolynomial.map embed D ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ embed.injective)).mpr hn
  simpa only [MvPolynomial.eval₂_eq_eval_map] using
    rayPolynomialEventuallyNonzero subspace q hq independent k E error b bp bl _ mapped

/-- With the actual algebraic coefficient field, a single piecewise
syndetic set permits cancellation of every fixed polynomial in the
orbit variables. No choice of a second complex embedding is made. -/
theorem algebraicReciprocalRayStableIdeal (external : PublishedEffectiveSubspaceTheorem)
    {I J : Type} [Fintype I] [Nonempty I] [Finite J]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℕ) (hb : 2 ≤ b) (matrix : (I → ℕ) → J → ℂ) :
    let points (s : I → ℕ) (i : I) := (b : ℂ)⁻¹ ^ (q i ^ s i)
    let coeff (t : ℕ) := orbitRegularValue embed points (fun i => k i t)
    let rows (t : ℕ) := matrix (fun i => k i t)
    ∃ Z, RayPiecewiseSyndetic Z ∧
      (∀ Y ⊆ Z, RayPiecewiseSyndetic Y →
        orbitRelationIdeal coeff rows Y = orbitRelationIdeal coeff rows Z) ∧
      ∀ (D : MvPolynomial I K), D ≠ 0 →
        ∀ P : MvPolynomial J (OrbitRegularRing embed points),
          MvPolynomial.C (algebraMap _ _ D) * P ∈ orbitRelationIdeal coeff rows Z →
            P ∈ orbitRelationIdeal coeff rows Z := by
  let points (s : I → ℕ) (i : I) := (b : ℂ)⁻¹ ^ (q i ^ s i)
  let coeff (t : ℕ) := orbitRegularValue embed points (fun i => k i t)
  let rows (t : ℕ) := matrix (fun i => k i t)
  obtain ⟨Z, hz, stab⟩ := exists_stableOrbitRelationIdeal coeff rows
  refine ⟨Z, hz, stab, ?_⟩
  intro D dn P member
  refine orbitRelationIdeal_cancelEventually coeff rows hz stab _ _ ?_ member
  have qsub := rationalPadicSubspaceOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace
      (normalizedOfEffectiveRationalPrimePlaces (overRationalsOfPublishedEffectiveSubspace external)))
  have large : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  filter_upwards [scalarAlgebraicPolynomialEventuallyNonzero qsub q hq independent k E error
    (b : ℝ)⁻¹ (inv_pos.mpr (zero_lt_one.trans large)) (inv_lt_one_of_one_lt₀ large) D dn] with t ht
  simpa only [MvPolynomial.eval₂Hom_C, coeff, orbitRegularValue_polynomial, points,
    Complex.ofReal_inv, Complex.ofReal_natCast] using ht

end ArticleI.Manuscript
