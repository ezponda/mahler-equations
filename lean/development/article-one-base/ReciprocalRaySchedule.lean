import RayScheduleLattice
import ScalarRayRelationIdeal

namespace ArticleI.Manuscript
open Filter
open scoped BigOperators

/-- One positive monotone trajectory respects all rational rate
relations and works for every nonzero absolutely convergent expansion.
The trajectory is fixed before the expansion and its radius. -/
theorem reciprocalRayScheduleOfPublished (external : PublishedEffectiveSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (b : ℕ) (hb : 2 ≤ b) :
    ∃ (k : I → ℕ → ℕ) (E : ℕ),
      (∀ t i, 0 < k i t) ∧ (∀ i, Monotone (k i)) ∧
      (∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E) ∧
      (∀ a : I → ℚ, (∑ i, (a i : ℝ) / Real.log (q i : ℝ)) = 0 →
        ∀ t, (∑ i, a i * (k i t : ℚ)) = 0) ∧
      ∀ (r : ℝ), 0 < r → ∀ (c : (I → ℕ) → ℂ), c ≠ 0 →
        Summable (fun a => ‖c a‖ * r^(∑ i, a i)) →
        ∀ᶠ t : ℕ in atTop, ∃ v : ℂ, v ≠ 0 ∧
          HasSum (fun a => c a * ∏ i, ((((b : ℂ)⁻¹) ^ (q i ^ k i t)) ^ a i)) v := by
  obtain ⟨k, E, kp, mono, error, relations⟩ := scalarRayLatticeSchedule q hq
  exact ⟨k, E, kp, mono, error, relations,
    fun r rp c cn converges =>
      reciprocalRayGermHasNonzeroSumOfPublished external q hq independent k E error b hb r rp c cn converges⟩

/-- The selected trajectory and piecewise syndetic set work for all
nonzero polynomial denominators simultaneously. The matrix trajectory
can be any specified function of the iteration vector. -/
theorem reciprocalRayStableRelationData (external : PublishedEffectiveSubspaceTheorem)
    {I J : Type} [Fintype I] [Nonempty I] [Finite J]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (b : ℕ) (hb : 2 ≤ b) (matrix : (I → ℕ) → J → ℂ) :
    let points (s : I → ℕ) (i : I) := (b : ℂ)⁻¹ ^ (q i ^ s i)
    ∃ (k : I → ℕ → ℕ) (E : ℕ),
      (∀ t i, 0 < k i t) ∧ (∀ i, Monotone (k i)) ∧
      (∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E) ∧
      (∀ a : I → ℚ, (∑ i, (a i : ℝ) / Real.log (q i : ℝ)) = 0 →
        ∀ t, (∑ i, a i * (k i t : ℚ)) = 0) ∧
      let coeff (t : ℕ) := orbitRegularValue (RingHom.id ℂ) points (fun i => k i t)
      let rows (t : ℕ) := matrix (fun i => k i t)
      ∃ Z, RayPiecewiseSyndetic Z ∧
        (∀ Y ⊆ Z, RayPiecewiseSyndetic Y →
          orbitRelationIdeal coeff rows Y = orbitRelationIdeal coeff rows Z) ∧
        ∀ (D : MvPolynomial I ℂ), D ≠ 0 →
          ∀ P : MvPolynomial J (OrbitRegularRing (RingHom.id ℂ) points),
            MvPolynomial.C (algebraMap _ _ D) * P ∈ orbitRelationIdeal coeff rows Z →
              P ∈ orbitRelationIdeal coeff rows Z := by
  let points (s : I → ℕ) (i : I) := (b : ℂ)⁻¹ ^ (q i ^ s i)
  obtain ⟨k, E, kp, mono, error, relations⟩ := scalarRayLatticeSchedule q hq
  let coeff (t : ℕ) := orbitRegularValue (RingHom.id ℂ) points (fun i => k i t)
  let rows (t : ℕ) := matrix (fun i => k i t)
  obtain ⟨Z, hz, stab⟩ := exists_stableOrbitRelationIdeal coeff rows
  refine ⟨k, E, kp, mono, error, relations, Z, hz, stab, ?_⟩
  intro D dn P member
  refine orbitRelationIdeal_cancelEventually coeff rows hz stab _ _ ?_ member
  have qsub := rationalPadicSubspaceOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace
      (normalizedOfEffectiveRationalPrimePlaces (overRationalsOfPublishedEffectiveSubspace external)))
  have large : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  filter_upwards [rayPolynomialEventuallyNonzero qsub q hq independent k E error (b : ℝ)⁻¹
    (inv_pos.mpr (zero_lt_one.trans large)) (inv_lt_one_of_one_lt₀ large) D dn] with t ht
  simp only [MvPolynomial.eval₂Hom_C, coeff, orbitRegularValue_polynomial, points]
  have value : MvPolynomial.eval (fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t)) D ≠ 0 := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using ht
  exact value

end ArticleI.Manuscript
