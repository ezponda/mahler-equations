import RayOrbitCoefficients
import RayBlockMonomialAction

/-! Regularity under coordinate dilations and iteration of the
actual augmented companion matrices along the product orbit. -/
namespace ArticleI.Manuscript
open scoped BigOperators

set_option autoImplicit false

def rayShiftDepth {I : Type} [DecidableEq I] (i : I) (s : I → ℕ) : I → ℕ :=
  Function.update s i (s i + 1)

private noncomputable def rayShiftPolynomial {I : Type} [DecidableEq I]
    (q : I → ℕ) (i : I) : MvPolynomial I K →+* MvPolynomial I K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun j =>
    if j = i then MvPolynomial.X j ^ q i else MvPolynomial.X j

private theorem rayShiftPolynomial_eval {I : Type} [DecidableEq I] (q : I → ℕ) (α : K)
    (i : I) (s : I → ℕ) (P : MvPolynomial I K) :
    MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) (rayShiftPolynomial q i P) =
    MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α (rayShiftDepth i s)) P := by
  have eq : (MvPolynomial.eval₂Hom embed (rayBlockOrbitPoint q α s)).comp
      (rayShiftPolynomial q i) =
      MvPolynomial.eval₂Hom embed (rayBlockOrbitPoint q α (rayShiftDepth i s)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [rayShiftPolynomial, RingHom.comp_apply]
    · intro j
      by_cases ji : j = i
      · subst j
        simp [rayShiftPolynomial, RingHom.comp_apply, rayBlockOrbitPoint, rayShiftDepth,
          pow_succ (q i) (s i), pow_mul]
      · simp [rayShiftPolynomial, RingHom.comp_apply, rayBlockOrbitPoint, rayShiftDepth, ji]
  exact DFunLike.congr_fun eq P

/-- Substitution by the next iterate in one coordinate preserves
the everywhere regular orbit ring, including its denominators. -/
noncomputable def rayShiftRegular {I : Type} [DecidableEq I]
    (q : I → ℕ) (α : K) (i : I) : RayOrbitRing q α →+* RayOrbitRing q α :=
  IsLocalization.map (M := orbitDenominators embed (rayBlockOrbitPoint q α))
    (T := orbitDenominators embed (rayBlockOrbitPoint q α))
    (RayOrbitRing q α) (rayShiftPolynomial q i) fun P h => by
    change (∀ s, MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) (rayShiftPolynomial q i P) ≠ 0)
    intro s
    rw [rayShiftPolynomial_eval]
    exact h (rayShiftDepth i s)

theorem rayShiftRegular_value {I : Type} [DecidableEq I] (q : I → ℕ) (α : K)
    (i : I) (s : I → ℕ) (r : RayOrbitRing q α) :
    orbitRegularValue embed (rayBlockOrbitPoint q α) s (rayShiftRegular q α i r) =
    orbitRegularValue embed (rayBlockOrbitPoint q α) (rayShiftDepth i s) r := by
  have eq : (orbitRegularValue embed (rayBlockOrbitPoint q α) s).comp
      (rayShiftRegular q α i) =
      orbitRegularValue embed (rayBlockOrbitPoint q α) (rayShiftDepth i s) := by
    apply IsLocalization.ringHom_ext (orbitDenominators embed (rayBlockOrbitPoint q α))
    apply RingHom.ext
    intro P
    change orbitRegularValue embed (rayBlockOrbitPoint q α) s
      (rayShiftRegular q α i (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P)) =
      orbitRegularValue embed (rayBlockOrbitPoint q α) (rayShiftDepth i s) (algebraMap _ _ P)
    rw [rayShiftRegular, IsLocalization.map_eq, orbitRegularValue_polynomial,
      orbitRegularValue_polynomial, rayShiftPolynomial_eval]
  exact DFunLike.congr_fun eq r

/-- Each companion block has one rational matrix defined throughout
the product orbit. Its value equation uses the actual convergent
coordinates, with the augmentation equal to one. -/
theorem rayRegularOrbitBlock {I J : Type} [Fintype J] [DecidableEq J] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (α : K) (inside : InDisc α) (i : I) (x R : J → Series) (A : Matrix J J K)
    (unit : Function.Bijective A.mulVec)
    (convergesX : ∀ j, Converges (x j)) (rhs : ∀ j, AllowedRHS (R j))
    (equations : ∀ j, x j = R j + ∑ l, A j l • V (q i) (x l)) :
    ∃ (B : Matrix (Option J) (Option J) (RayOrbitRing q α)) (y : ℕ → J → ℂ),
      (∀ t, Values x (α ^ (q i ^ t)) (y t)) ∧
      (∀ s, IsUnit (B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s))) ∧
      (∀ s t : I → ℕ, s i = t i →
        B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
          B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) t)) ∧
      ∀ s : I → ℕ, ∀ j : Option J,
        j.elim (1 : ℂ) (y (s i)) =
          ((B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s)).mulVec
            (fun l : Option J => l.elim (1 : ℂ) (y (s i + 1)))) j := by
  classical
  obtain ⟨y, k, values, reg, inv, step⟩ :=
    homogeneousRayValuesOnOrbit (hq i) x R A unit convergesX rhs equations α inside
  choose r read using fun j => rayOrbitRegularForcing q hq α inside i (R j) (rhs j)
  let B : Matrix (Option J) (Option J) (RayOrbitRing q α)
    | none, none => 1
    | none, some _ => 0
    | some j, none => r j
    | some j, some l => rayOrbitConstant q α (A j l)
  have evaluate (s : I → ℕ) :
      B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
        (homogeneousRayMatrix A (k (s i))).map embed := by
    apply Matrix.ext
    intro j l
    cases j with
    | none =>
      cases l with
      | none =>
        change orbitRegularValue embed (rayBlockOrbitPoint q α) s 1 = embed 1
        simp
      | some l =>
        change orbitRegularValue embed (rayBlockOrbitPoint q α) s 0 = embed 0
        simp
    | some j =>
      cases l with
      | some l =>
        change orbitRegularValue embed (rayBlockOrbitPoint q α) s
          (rayOrbitConstant q α (A j l)) = embed (A j l)
        exact rayOrbitConstant_value q α s _
      | none =>
        change orbitRegularValue embed (rayBlockOrbitPoint q α) s (r j) = embed (k (s i) j)
        obtain ⟨a, _, value, seriesSum⟩ := read j s
        have oldValue : HasSum (term (R j) (rayBlockOrbitPoint q α s i)) (embed (k (s i) j)) := by
          have size : ‖rayBlockOrbitPoint q α s i‖ < 1 := by
            change ‖embed (α ^ (q i ^ s i))‖ < 1
            rw [map_pow, norm_pow]
            exact pow_lt_one₀ (norm_nonneg _) inside.2 (pow_ne_zero _ (by have := hq i; omega))
          have total := ((rhsConverges (rhs j)) _ size).of_norm.hasSum
          rwa [regularSum (reg (s i) j) total] at total
        exact value.trans (seriesSum.unique oldValue)
  refine ⟨B, y, values, ?_, ?_, fun s j => ?_⟩
  · intro s
    rw [evaluate s]
    exact ((Matrix.mulVec_surjective_iff_isUnit).mp (inv (s i)).2).map embed.mapMatrix
  · intro s t same
    rw [evaluate s, evaluate t, same]
  · rw [evaluate s]
    exact step (s i) j

/-- At each finite depth the entire cocycle is a matrix of rational
functions regular on the same full orbit. -/
noncomputable def rayRegularOrbitIterate {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (α : K) (i : I) (B : Matrix J J (RayOrbitRing q α)) :
    ℕ → Matrix J J (RayOrbitRing q α)
  | 0 => 1
  | n+1 => B * (rayRegularOrbitIterate q α i B n).map (rayShiftRegular q α i)

theorem rayRegularOrbitIterate_value {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (α : K) (i : I) (B : Matrix J J (RayOrbitRing q α)) (y : ℕ → J → ℂ)
    (step : ∀ s : I → ℕ, y (s i) =
      (B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s)).mulVec (y (s i + 1)))
    (s : I → ℕ) (n : ℕ) :
    y (s i) = ((rayRegularOrbitIterate q α i B n).map
      (orbitRegularValue embed (rayBlockOrbitPoint q α) s)).mulVec (y (s i + n)) := by
  induction n generalizing s with
  | zero => simp [rayRegularOrbitIterate, Matrix.map_one]
  | succ n previous =>
    have shifted := previous (rayShiftDepth i s)
    have coordinate : rayShiftDepth i s i = s i + 1 := by simp [rayShiftDepth]
    rw [coordinate, Nat.add_right_comm] at shifted
    have entries : ((rayRegularOrbitIterate q α i B n).map (rayShiftRegular q α i)).map
        (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
        (rayRegularOrbitIterate q α i B n).map
          (orbitRegularValue embed (rayBlockOrbitPoint q α) (rayShiftDepth i s)) := by
      ext j l
      exact rayShiftRegular_value q α i s _
    rw [rayRegularOrbitIterate, Matrix.map_mul (f := orbitRegularValue embed _ s), entries,
      ← Matrix.mulVec_mulVec]
    rw [Nat.add_assoc] at shifted
    rw [← shifted]
    exact step s

theorem rayRegularOrbitIterate_isUnit {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (α : K) (i : I) (B : Matrix J J (RayOrbitRing q α))
    (hB : ∀ s, IsUnit (B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s)))
    (s : I → ℕ) (n : ℕ) :
    IsUnit ((rayRegularOrbitIterate q α i B n).map
      (orbitRegularValue embed (rayBlockOrbitPoint q α) s)) := by
  induction n generalizing s with
  | zero => simp [rayRegularOrbitIterate, Matrix.map_one]
  | succ n previous =>
    have entries : ((rayRegularOrbitIterate q α i B n).map (rayShiftRegular q α i)).map
        (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
        (rayRegularOrbitIterate q α i B n).map
          (orbitRegularValue embed (rayBlockOrbitPoint q α) (rayShiftDepth i s)) := by
      ext j l
      exact rayShiftRegular_value q α i s _
    rw [rayRegularOrbitIterate, Matrix.map_mul (f := orbitRegularValue embed _ s), entries]
    exact (hB s).mul (previous (rayShiftDepth i s))

private theorem rayRegularOrbitIterate_succ_eval {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (α : K) (i : I) (B : Matrix J J (RayOrbitRing q α)) (s : I → ℕ) (n : ℕ) :
    (rayRegularOrbitIterate q α i B (n+1)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) *
        (rayRegularOrbitIterate q α i B n).map
          (orbitRegularValue embed (rayBlockOrbitPoint q α) (rayShiftDepth i s)) := by
  rw [rayRegularOrbitIterate, Matrix.map_mul (f := orbitRegularValue embed _ s)]
  congr 1
  apply Matrix.ext
  intro u v
  exact rayShiftRegular_value q α i s _

private theorem rayRegularOrbitIterate_coord {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (α : K) (i : I) (B : Matrix J J (RayOrbitRing q α))
    (hB : ∀ s t : I → ℕ, s i = t i →
      B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
        B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) t))
    (n : ℕ) (s t : I → ℕ) (same : s i = t i) :
    (rayRegularOrbitIterate q α i B n).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      (rayRegularOrbitIterate q α i B n).map (orbitRegularValue embed (rayBlockOrbitPoint q α) t) := by
  induction n generalizing s t with
  | zero => simp [rayRegularOrbitIterate, Matrix.map_one]
  | succ n ih =>
    rw [rayRegularOrbitIterate_succ_eval, rayRegularOrbitIterate_succ_eval, hB s t same,
      ih (rayShiftDepth i s) (rayShiftDepth i t) (by simp [rayShiftDepth, same])]

/-- At the level of evaluations the companion block satisfies the
cocycle identity with both current and translated points. -/
theorem rayRegularOrbitIterate_add_eval {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (α : K) (i : I) (B : Matrix J J (RayOrbitRing q α))
    (hB : ∀ s t : I → ℕ, s i = t i →
      B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
        B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) t))
    (n m : ℕ) (s t : I → ℕ) (same : t i = s i + n) :
    (rayRegularOrbitIterate q α i B (n+m)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      (rayRegularOrbitIterate q α i B n).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) *
      (rayRegularOrbitIterate q α i B m).map (orbitRegularValue embed (rayBlockOrbitPoint q α) t) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_add, rayRegularOrbitIterate]
    have id : (1 : Matrix J J (RayOrbitRing q α)).map
        (orbitRegularValue embed (rayBlockOrbitPoint q α) s) = 1 :=
      (orbitRegularValue embed (rayBlockOrbitPoint q α) s).mapMatrix.map_one
    rw [id, one_mul]
    exact rayRegularOrbitIterate_coord q α i B hB m s t (by simpa using same.symm)
  | succ n ih =>
    have step : t i = rayShiftDepth i s i + n := by
      simp only [rayShiftDepth, Function.update_self]
      omega
    rw [Nat.succ_add, rayRegularOrbitIterate_succ_eval, rayRegularOrbitIterate_succ_eval,
      ih _ step, mul_assoc]

/-- Evaluation of the full block matrix at an arbitrary product-orbit point. -/
noncomputable def rayEvaluatedBlockMatrix {I : Type} [DecidableEq I] {U : I → Type}
    {q : I → ℕ} {α : K} (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (s d : I → ℕ) : Matrix (Sigma U) (Sigma U) ℂ :=
  Matrix.blockDiagonal' fun i =>
    (M i (d i)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s)

/-- The regular coefficient matrix before it is evaluated. -/
noncomputable def rayRegularBlockMatrix {I : Type} [DecidableEq I] {U : I → Type}
    {q : I → ℕ} {α : K} (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (d : I → ℕ) : Matrix (Sigma U) (Sigma U) (RayOrbitRing q α) :=
  Matrix.blockDiagonal' fun i => M i (d i)

theorem rayRegularBlockMatrix_eval {I : Type} [DecidableEq I] {U : I → Type}
    {q : I → ℕ} {α : K} (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (s d : I → ℕ) :
    (rayRegularBlockMatrix M d).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      rayEvaluatedBlockMatrix M s d := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases eq : i = j
  · subst j
    simp [rayRegularBlockMatrix, rayEvaluatedBlockMatrix, Matrix.map_apply]
  · simp [rayRegularBlockMatrix, rayEvaluatedBlockMatrix, Matrix.map_apply,
      Matrix.blockDiagonal'_apply_ne _ _ _ eq]

/-- Evaluation of a block trajectory at the original point. -/
noncomputable def rayEvaluatedBlockTrajectory {I : Type} [DecidableEq I] {U : I → Type}
    {q : I → ℕ} {α : K} (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (d : I → ℕ) : Matrix (Sigma U) (Sigma U) ℂ :=
  rayEvaluatedBlockMatrix M 0 d

end ArticleI.Manuscript
