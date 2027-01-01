import RayCertifiedMonomialRelations
import RayAuxiliaryOrbitTransport

/-! The relation transport on the regular block matrices also
controls the monomial matrix used in the auxiliary argument. -/
namespace ArticleI.Manuscript

open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem rayMonomialOrbit_transport {S W A R : Type} [Fintype S] [AddCommMonoid W]
    [CommRing A] [CommRing R] (w : S → W) (d : W)
    [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (ev : ℕ → A →+* ℂ) (B : ℕ → Matrix S S ℂ)
    (weight : ∀ t, RayWeightPreserving w (B t)) (Z : Set ℕ)
    (φ : A →+* R) (G : Matrix S S R)
    (transport : ∀ Q ∈ orbitRelationIdeal ev (fun t (uv : S × S) => B t uv.1 uv.2) Z,
      eval₂Hom φ (fun (uv : S × S) => G uv.1 uv.2) Q = 0) :
    ∃ wt : RayWeightPreserving w G,
      ∀ P ∈ orbitRelationIdeal ev (fun t (uv : RayGradeMonomials w d × RayGradeMonomials w d) => rayMonomialMatrix w d (B t) (weight t) uv.1 uv.2) Z,
        eval₂Hom φ (fun (uv : RayGradeMonomials w d × RayGradeMonomials w d) => rayMonomialMatrix w d G wt uv.1 uv.2) P = 0 := by
  obtain ⟨pull, eval, relation⟩ := rayMonomialOrbitIdeal_pullback (A := A) w d
  have preserve : RayWeightPreserving w G := by
    intro i j ne
    have mem : X ((i,j) : S × S) ∈ orbitRelationIdeal ev (fun t (uv : S × S) => B t uv.1 uv.2) Z := by
      rw [mem_orbitRelationIdeal]
      intro t _
      simpa only [eval₂Hom_X'] using weight t i j ne
    simpa only [eval₂Hom_X'] using transport (X (i,j)) mem
  refine ⟨preserve, fun P member => ?_⟩
  rw [← eval φ G preserve P]
  rw [relation ev B weight Z, Ideal.mem_comap] at member
  exact transport _ member

/-- After normalization, the same monomial matrix annihilates the
Taylor truncation of the auxiliary tuple in the transported ring. -/
theorem rayCertifiedMonomialNormalize_transport {Z S W R : Type}
    [Fintype S] [AddCommMonoid W] [CommRing R]
    (w : S → W) (d : W)
    [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (q : Z → ℕ) (α : K) (k : ℕ → Z → ℕ) (B : ℕ → Matrix S S ℂ)
    (weight : ∀ t, RayWeightPreserving w (B t)) {U : Set ℕ} (hU : RayPiecewiseSyndetic U)
    (I : RayAuxiliaryIdeal K (RayGradeMonomials w d × RayGradeMonomials w d) Z)
    (gauge : Matrix (RayGradeMonomials w d) (RayGradeMonomials w d) K)
    (P : MvPolynomial (RayGradeMonomials w d × RayGradeMonomials w d) (MvPolynomial Z K))
    (φ : RayOrbitRing q α →+* R) (G : Matrix S S R) :
    let point (t : ℕ) := rayBlockOrbitPoint q α (k t)
    let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
    let rows (t : ℕ) (uv : RayGradeMonomials w d × RayGradeMonomials w d) :=
      rayMonomialMatrix w d (B t) (weight t) uv.1 uv.2
    let L := orbitRelationIdeal coeff rows U
    (∀ T ⊆ U, RayPiecewiseSyndetic T → orbitRelationIdeal coeff (fun t (uv : S × S) => B t uv.1 uv.2) T =
      orbitRelationIdeal coeff (fun t (uv : S × S) => B t uv.1 uv.2) U) →
    (∀ D : MvPolynomial Z K, D ≠ 0 → ∀ᶠ t : ℕ in Filter.atTop, eval₂ embed (point t) D ≠ 0) →
    (∀ Q ∈ I, RaySaturatedRelation q α L Q) →
    (∀ Q ∈ orbitRelationIdeal coeff (fun t (uv : S × S) => B t uv.1 uv.2) U,
      eval₂Hom φ (fun (uv : S × S) => G uv.1 uv.2) Q = 0) →
    rayAuxiliaryQuotientMap (rayAuxiliaryGaugeIdeal gauge I) P = 0 →
    ∃ wt : RayWeightPreserving w G,
      eval₂Hom (φ.comp (algebraMap (MvPolynomial Z K) (RayOrbitRing q α)))
        (fun (ij : RayGradeMonomials w d × RayGradeMonomials w d) => ((gauge.map (φ.comp (rayOrbitConstant q α))) *
          rayMonomialMatrix w d G wt) ij.1 ij.2) P = 0 := by
  dsimp only
  intro stable nonzero sat transport cutoff
  let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
  obtain ⟨wt, moves⟩ := rayMonomialOrbit_transport w d coeff B weight U φ G transport
  obtain ⟨pull, _, eq⟩ := rayMonomialOrbitIdeal_pullback (A := RayOrbitRing q α) w d
  refine ⟨wt, ?_⟩
  apply rayAuxiliaryNormalize_transport q α k _ hU I gauge P φ (rayMonomialMatrix w d G wt)
    _ nonzero sat moves cutoff
  intro T sub many
  rw [eq, eq, stable T sub many]

/-- The anchor normalization identifies the translated matrix with the
unshifted arithmetic trajectory, at precisely the same target depth. -/
theorem rayNormalizedTrajectory_atAnchor {I : Type} [Fintype I] [DecidableEq I] {U : I → Type} [∀ i, Fintype (U i)]
    {q : I → ℕ} {α : K} (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (law : ∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
      rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e)
    (k : ℕ → I → ℕ) (monotone : ∀ i, Monotone fun t => k t i)
    (t₀ : ℕ) (A S : Matrix (Sigma U) (Sigma U) ℂ)
    (anchor : A*S = rayEvaluatedBlockTrajectory M (k t₀)) :
    ∀ t ≥ t₀,
      (A*S) * rayEvaluatedBlockMatrix M (k t₀) (k t-k t₀) = rayEvaluatedBlockTrajectory M (k t) := by
  intro t ht
  have split : k t₀ + (k t-k t₀) = k t := by
    funext i
    exact Nat.add_sub_of_le (monotone i ht)
  rw [anchor]
  simpa only [rayEvaluatedBlockTrajectory, zero_add, split] using (law 0 (k t₀) (k t-k t₀)).symm

/-- The exact equality survives the monomial representation used
by the auxiliary and therefore preserves all certified heights. -/
theorem rayNormalizedMonomial_atAnchor {I : Type} [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] {q : I → ℕ} {α : K}
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (law : ∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
      rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e)
    (k : ℕ → I → ℕ) (monotone : ∀ i, Monotone fun t => k t i)
    (t₀ t : ℕ) (ht : t₀ ≤ t) (A S : Matrix (Sigma U) (Sigma U) ℂ)
    (anchor : A*S = rayEvaluatedBlockTrajectory M (k t₀))
    (d : I → ℕ) :
    let w := rayBlockWeight (J := U)
    let G := RayGradeMonomials w d
    letI : Fintype G := @Fintype.ofFinite G (rayBlockGrade_finite d)
    letI : DecidableEq G := Classical.decEq G
    let translated := (A*S) * rayEvaluatedBlockMatrix M (k t₀) (k t-k t₀)
    ∃ wt : RayWeightPreserving w translated,
      rayMonomialMatrix w d translated wt = rayMonomialMatrix w d
        (rayEvaluatedBlockTrajectory M (k t)) (rayBlockDiagonal_preservesDegree fun i =>
          (M i (k t i)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0)) := by
  have eq := rayNormalizedTrajectory_atAnchor M law k monotone t₀ A S anchor t ht
  have identical (B C : Matrix (Sigma U) (Sigma U) ℂ) (same : B = C)
      (wC : RayWeightPreserving (rayBlockWeight (J := U)) C) :
      ∃ wB : RayWeightPreserving (rayBlockWeight (J := U)) B,
        let G := RayGradeMonomials (rayBlockWeight (J := U)) d
        letI : Fintype G := @Fintype.ofFinite G (rayBlockGrade_finite d)
        letI : DecidableEq G := Classical.decEq G
        rayMonomialMatrix _ d B wB = rayMonomialMatrix _ d C wC := by
    subst B
    exact ⟨wC, rfl⟩
  exact identical _ _ eq (rayBlockDiagonal_preservesDegree fun i =>
    (M i (k t i)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))

end ArticleI.Manuscript
