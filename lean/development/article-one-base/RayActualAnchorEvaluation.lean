import RayActualMonomialEquation
import RayCertifiedNormalization

/-! The analytic companion at a point of the orbit is the arithmetic
matrix used in the normalized centre evaluation. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem rayAnalyticCompanionIterate_atOrbit {I J : Type}
    [DecidableEq I] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (α : K) (inside : InDisc α) (i : I)
    (R : J → Series) (A : Matrix J J K) (rhs : ∀ j, AllowedRHS (R j))
    (B : Matrix (Option J) (Option J) (RayOrbitRing q α))
    (r : ℕ → J → K)
    (values : ∀ t j, HasSum (term (R j) (embed (α^(q i^t)))) (embed (r t j)))
    (numeric : ∀ s, B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      (homogeneousRayMatrix A (r (s i))).map embed)
    (s : I → ℕ) (n : ℕ) :
    rayAnalyticCompanionIterate (q i) R A (rayBlockOrbitPoint q α s i) n =
      (rayRegularOrbitIterate q α i B n).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) := by
  have coord (s' t : I → ℕ) (same : s' i = t i) :
      B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s') =
        B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) t) := by
    rw [numeric, numeric, same]
  induction n with
  | zero => simp [rayAnalyticCompanionIterate, rayRegularOrbitIterate, Matrix.map_one]
  | succ n ih =>
    let t := Function.update s i (s i+n)
    have ts : t i = s i+n := Function.update_self _ _ _
    have point : rayBlockOrbitPoint q α s i ^ (q i ^ n) = rayBlockOrbitPoint q α t i := by
      simp only [rayBlockOrbitPoint, ts, pow_add, pow_mul, map_pow]
    have analyticStep : rayAnalyticCompanionStep R A (rayBlockOrbitPoint q α t i) =
        B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) t) := by
      rw [numeric t]
      ext j l
      cases j <;> cases l
      · change 1 = embed 1
        exact (map_one _).symm
      · change 0 = embed 0
        exact (map_zero _).symm
      · change rayAnalyticSum (R _) (rayBlockOrbitPoint q α t i) = embed (r (t i) _)
        exact (((rhsConverges (rhs _)) _ (rayOrbitPoint_inside q t α inside hq i)).of_norm.hasSum).unique
          (values (t i) _)
      · rfl
    change rayAnalyticCompanionIterate (q i) R A (rayBlockOrbitPoint q α s i) n *
      rayAnalyticCompanionStep R A (rayBlockOrbitPoint q α s i ^ (q i ^ n)) = _
    rw [ih, point, analyticStep, rayRegularOrbitIterate_add_eval q α i B coord n 1 s t ts]
    have single : rayRegularOrbitIterate q α i B 1 = B := by simp [rayRegularOrbitIterate, Matrix.map_one]
    rw [single]

theorem rayAnalyticBlockMatrix_atOrbit {I : Type} [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (α : K) (inside : InDisc α)
    (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K) (rhs : ∀ i j, AllowedRHS (R i j))
    (B : ∀ i, Matrix (Option (J i)) (Option (J i)) (RayOrbitRing q α))
    (r : ∀ i, ℕ → J i → K)
    (values : ∀ i t j, HasSum (term (R i j) (embed (α^(q i^t)))) (embed (r i t j)))
    (numeric : ∀ i s, (B i).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      (homogeneousRayMatrix (A i) (r i (s i))).map embed)
    (s d : I → ℕ) :
    rayAnalyticBlockMatrix q R A (rayBlockOrbitPoint q α s) d =
      rayEvaluatedBlockMatrix (fun i => rayRegularOrbitIterate q α i (B i)) s d := by
  unfold rayAnalyticBlockMatrix rayEvaluatedBlockMatrix
  congr 1
  funext i
  exact rayAnalyticCompanionIterate_atOrbit q hq α inside i (R i) (A i) (rhs i) (B i) (r i)
    (values i) (numeric i) s (d i)

theorem rayActualNormalizedCentre {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (α : K) (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K)
    (M : ∀ i, ℕ → Matrix (Option (J i)) (Option (J i)) (RayOrbitRing q α))
    (law : ∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
      rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e)
    (anchor : I → ℂ) (k : ℕ → I → ℕ) (mono : ∀ i, Monotone fun t => k t i)
    (t₀ t : ℕ) (before : t₀ ≤ t) (anchorEq : anchor = rayBlockOrbitPoint q α (k t₀))
    (matrixEq : rayAnalyticBlockMatrix q R A anchor (k t-k t₀) =
      rayEvaluatedBlockMatrix M (k t₀) (k t-k t₀)) (d : I → ℕ) :
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let T (u : ℕ) := rayEvaluatedBlockTrajectory M (k u)
    let weight (u : ℕ) : RayWeightPreserving w (T u) := rayBlockDiagonal_preservesDegree
      (fun i => (M i (k u i)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))
    let B := rayAnalyticBlockMatrix q R A anchor (k t-k t₀)
    let wtB : RayWeightPreserving w B := rayAnalyticBlockMatrix_weight q R A anchor (k t-k t₀)
    rayCoordinateAdvance q (k t-k t₀) anchor = rayBlockOrbitPoint q α (k t) ∧
      rayMonomialMatrix w d (T t₀) (weight t₀) * rayMonomialMatrix w d B wtB =
        rayMonomialMatrix w d (T t) (weight t) := by
  dsimp only
  have split : k t₀ + (k t-k t₀) = k t := by
    funext i
    exact Nat.add_sub_of_le (mono i before)
  refine ⟨by rw [anchorEq, rayCoordinateAdvance_point, split], ?_⟩
  let w := rayBlockWeight (J := fun i => Option (J i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  let T (u : ℕ) := rayEvaluatedBlockTrajectory M (k u)
  let B := rayAnalyticBlockMatrix q R A anchor (k t-k t₀)
  let weight (u : ℕ) : RayWeightPreserving w (T u) := rayBlockDiagonal_preservesDegree
    (fun i => (M i (k u i)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))
  let wtB : RayWeightPreserving w B := rayAnalyticBlockMatrix_weight q R A anchor (k t-k t₀)
  have matrix : T t₀ * B = T t := by
    change T t₀ * rayAnalyticBlockMatrix q R A anchor (k t-k t₀) = T t
    rw [matrixEq]
    simpa only [T, rayEvaluatedBlockTrajectory, zero_add, split] using
      (law 0 (k t₀) (k t-k t₀)).symm
  calc
    _ = rayMonomialMatrix w d (T t₀ * B) ((weight t₀).mul wtB) :=
      (rayMonomialMatrix_mul w d (T t₀) B (weight t₀) wtB).symm
    _ = _ := by congr

end ArticleI.Manuscript
