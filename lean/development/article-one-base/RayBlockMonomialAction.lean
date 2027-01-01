import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Block-homogeneous monomial substitutions for §7.2.1 of
Adamczewski--Faverjon. The action is expressed on the polynomial module
before choosing an enumeration of its monomial basis. -/
namespace ArticleI.Manuscript
open MvPolynomial Finset
open scoped BigOperators

noncomputable def rayMatrixSubstitution {R σ : Type} [CommRing R] [Fintype σ]
    (B : Matrix σ σ R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => ∑ j, C (B i j) * X j

@[simp] theorem rayMatrixSubstitution_X {R σ : Type} [CommRing R] [Fintype σ]
    (B : Matrix σ σ R) (i : σ) :
    rayMatrixSubstitution B (X i) = ∑ j, C (B i j) * X j := by
  simp [rayMatrixSubstitution]

@[simp] theorem rayMatrixSubstitution_C {R σ : Type} [CommRing R] [Fintype σ]
    (B : Matrix σ σ R) (r : R) : rayMatrixSubstitution B (C r) = C r := by
  simp [rayMatrixSubstitution]

/-- On pullbacks, the order of composition reverses the order of
multiplication of the forward matrices. -/
theorem rayMatrixSubstitution_comp {R σ : Type} [CommRing R] [Fintype σ]
    (B D : Matrix σ σ R) :
    (rayMatrixSubstitution D).comp (rayMatrixSubstitution B) = rayMatrixSubstitution (B * D) := by
  classical
  ext i : 1
  simp only [AlgHom.comp_apply, rayMatrixSubstitution_X, map_sum, map_mul, rayMatrixSubstitution_C,
    Matrix.mul_apply, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

@[simp] theorem rayMatrixSubstitution_one {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] :
    rayMatrixSubstitution (1 : Matrix σ σ R) = AlgHom.id R _ := by
  ext i : 1
  simp [Matrix.one_apply, apply_ite]

private theorem substitution_preservesWeight {R σ M : Type} [CommRing R] [Fintype σ]
    [AddCommMonoid M] (w : σ → M) (g : σ → MvPolynomial σ R)
    (weights : ∀ i, (g i).IsWeightedHomogeneous w (w i))
    {P : MvPolynomial σ R} {d : M} (h : P.IsWeightedHomogeneous w d) :
    (aeval g P).IsWeightedHomogeneous w d := by
  classical
  have asSum := congrArg (aeval g) P.as_sum
  rw [asSum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  have read := h (mem_support_iff.mp ha)
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← read, Finsupp.weight_eq_sum]
  exact ((IsWeightedHomogeneous.prod univ (fun i => (g i) ^ a i) (fun i => a i • w i)
    (fun i _ => (weights i).pow _)).C_mul _)

def RayWeightPreserving {R σ M : Type} [Zero R] (w : σ → M) (B : Matrix σ σ R) : Prop :=
  ∀ i j, w i ≠ w j → B i j = 0

/-- A block-diagonal substitution preserves the exact weight, for
example the vector of degrees in all blocks. -/
theorem rayMatrixSubstitution_preservesWeight {R σ M : Type} [CommRing R] [Fintype σ]
    [AddCommMonoid M] (w : σ → M) (B : Matrix σ σ R) (hB : RayWeightPreserving w B)
    {P : MvPolynomial σ R} {d : M} (h : P.IsWeightedHomogeneous w d) :
    (rayMatrixSubstitution B P).IsWeightedHomogeneous w d := by
  apply substitution_preservesWeight w _ _ h
  intro i
  apply IsWeightedHomogeneous.sum
  intro j _
  by_cases eq : w i = w j
  · rw [eq]
    exact (isWeightedHomogeneous_X R w j).C_mul _
  · rw [hB i j eq, map_zero, zero_mul]
    exact isWeightedHomogeneous_zero R w _

theorem RayWeightPreserving.mul {R σ M : Type} [CommRing R] [Fintype σ] {w : σ → M}
    {B D : Matrix σ σ R} (hB : RayWeightPreserving w B) (hD : RayWeightPreserving w D) :
    RayWeightPreserving w (B * D) := by
  intro i j ne
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases side : w i = w k
  · rw [hD k j (fun eq => ne (side.trans eq)), mul_zero]
  · rw [hB i k side, zero_mul]

/-- The actual matrix substitution on a fixed multidegree submodule. -/
noncomputable def rayHomogeneousAction {R σ M : Type} [CommRing R] [Fintype σ]
    [AddCommMonoid M] (w : σ → M) (d : M) (B : Matrix σ σ R) (hB : RayWeightPreserving w B) :
    weightedHomogeneousSubmodule R w d →ₗ[R] weightedHomogeneousSubmodule R w d where
  toFun P := ⟨rayMatrixSubstitution B P.val, rayMatrixSubstitution_preservesWeight w B hB P.property⟩
  map_add' P Q := Subtype.ext (map_add (rayMatrixSubstitution B) P.val Q.val)
  map_smul' r P := Subtype.ext ((rayMatrixSubstitution B).toLinearMap.map_smul r P.val)

/-- Composition holds on the fixed multidegree as required when
iterating the Mahler matrices. -/
theorem rayHomogeneousAction_comp {R σ M : Type} [CommRing R] [Fintype σ]
    [AddCommMonoid M] (w : σ → M) (d : M) (B D : Matrix σ σ R)
    (hB : RayWeightPreserving w B) (hD : RayWeightPreserving w D) :
    (rayHomogeneousAction w d D hD).comp (rayHomogeneousAction w d B hB) =
      rayHomogeneousAction w d (B * D) (hB.mul hD) := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  exact DFunLike.congr_fun (rayMatrixSubstitution_comp B D) P.val

/-- The grading for the actual monomial blocks is a vector of
ordinary degrees, one degree for each system. -/
noncomputable def rayBlockWeight {I : Type} [DecidableEq I] {J : I → Type}
    (i : Sigma J) : I → ℕ := Pi.single i.1 1

theorem rayBlockWeight_eq_blockDegree {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (a : (Sigma J) →₀ ℕ) (i : I) :
    Finsupp.weight rayBlockWeight a i = ∑ j : J i, a ⟨i, j⟩ := by
  classical
  rw [Finsupp.weight_eq_sum, Finset.sum_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [rayBlockWeight]
  · intro j _ ne
    apply Finset.sum_eq_zero
    intro k _
    simp [rayBlockWeight, Pi.single_eq_of_ne ne.symm]
  · simp

theorem rayBlockDiagonal_preservesDegree {R I : Type} [CommRing R] [DecidableEq I]
    {J : I → Type} (B : ∀ i, Matrix (J i) (J i) R) :
    RayWeightPreserving rayBlockWeight (Matrix.blockDiagonal' B) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ ne
  exact Matrix.blockDiagonal'_apply_ne _ _ _ (fun eq => ne (by simp [rayBlockWeight, eq]))

theorem rayHomogeneousAction_one {R σ M : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    [AddCommMonoid M] (w : σ → M) (d : M) (h : RayWeightPreserving w (1 : Matrix σ σ R)) :
    rayHomogeneousAction w d 1 h = LinearMap.id := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  change rayMatrixSubstitution (1 : Matrix σ σ R) P.val = P.val
  rw [rayMatrixSubstitution_one]
  rfl

/-- On the fixed multidegree, the inverse substitution is the
substitution by the inverse of the forward matrix. -/
theorem rayHomogeneousAction_inverse {R σ M : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    [AddCommMonoid M] (w : σ → M) (d : M) (B D : Matrix σ σ R)
    (hB : RayWeightPreserving w B) (hD : RayWeightPreserving w D) (inv : B * D = 1) :
    (rayHomogeneousAction w d D hD).comp (rayHomogeneousAction w d B hB) = LinearMap.id := by
  rw [rayHomogeneousAction_comp]
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  change rayMatrixSubstitution (B * D) P.val = P.val
  rw [inv, rayMatrixSubstitution_one]
  rfl

end ArticleI.Manuscript
