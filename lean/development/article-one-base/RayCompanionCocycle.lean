import RayOrbitCocycle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ArticleI.Manuscript
open scoped BigOperators

set_option autoImplicit false

private theorem unit_blockDiagonal {I : Type} [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (B : ∀ i, Matrix (U i) (U i) ℂ) (hB : ∀ i, IsUnit (B i)) :
    IsUnit (Matrix.blockDiagonal' B) := by
  choose v hv using hB
  let V : (∀ i, Matrix (U i) (U i) ℂ)ˣ :=
    ⟨fun i => (v i : Matrix (U i) (U i) ℂ), fun i => ((v i)⁻¹ : (Matrix (U i) (U i) ℂ)ˣ),
      funext fun i => (v i).val_inv, funext fun i => (v i).inv_val⟩
  have vB : ↑V = B := funext hv
  exact (show IsUnit B from ⟨V, vB⟩).map (Matrix.blockDiagonal'RingHom U ℂ)

/-- Simultaneous companion cocycles with precisely one unit matrix for
each block and depth. The distinguished augmentation is still one. -/
theorem rayOrbitCocycles {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (α : K) (inside : InDisc α)
    (x R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K)
    (unit : ∀ i, Function.Bijective (A i).mulVec)
    (convergesX : ∀ i j, Converges (x i j)) (rhs : ∀ i j, AllowedRHS (R i j))
    (equations : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l)) :
    ∃ (M : ∀ i, ℕ → Matrix (Option (J i)) (Option (J i)) (RayOrbitRing q α))
      (y : ∀ i, ℕ → Option (J i) → ℂ),
      (∀ i t, y i t none = 1) ∧
      (∀ i t j, HasSum (term (x i j) (embed (α ^ (q i ^ t)))) (y i t (some j))) ∧
      (∀ i s n, y i (s i) = ((M i n).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s)).mulVec
        (y i (s i + n))) ∧
      (∀ i s n, IsUnit ((M i n).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s))) ∧
      (∀ i, M i 0 = 1) ∧
      (∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
        rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e) ∧
      ∀ d : I → ℕ, (rayEvaluatedBlockTrajectory M d).det ≠ 0 := by
  choose B y vals units coord step using fun i => rayRegularOrbitBlock q hq α inside i
    (x i) (R i) (A i) (unit i) (convergesX i) (rhs i) (equations i)
  let back (i : I) (n : ℕ) : Option (J i) → ℂ := fun j => j.elim 1 (y i n)
  let M (i : I) := rayRegularOrbitIterate q α i (B i)
  have matrixUnit i s n : IsUnit ((M i n).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s)) :=
    rayRegularOrbitIterate_isUnit q α i (B i) (units i) s n
  refine ⟨M, back, fun _ _ => rfl, vals, ?_, matrixUnit, fun _ => rfl, ?_, ?_⟩
  · intro i s n
    exact rayRegularOrbitIterate_value q α i (B i) (back i)
      (fun s' => funext (step i s')) s n
  · intro s d e
    unfold rayEvaluatedBlockMatrix
    rw [← Matrix.blockDiagonal'_mul]
    congr 1
    funext i
    exact rayRegularOrbitIterate_add_eval q α i (B i) (coord i) (d i) (e i) s (s+d) rfl
  · intro d
    have invertible := unit_blockDiagonal _ fun i => matrixUnit i 0 (d i)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp invertible).ne_zero

/-- The cocycle matrices on all actual blocks supplied by the
reciprocal companion construction. Their evaluation at the original
point gives an invertible block trajectory indexed by the depths. -/
theorem rayCompanionCocycles {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (g : ∀ i, J i → Series) (sys : ∀ i, RegularRaySystem (q i) (g i))
    (α : K) (inside : InDisc α) :
    let U (i : I) := Option (Σ j : J i, Fin ((sys i).degree j + 1))
    letI : ∀ i, DecidableEq (Σ j : J i, Fin ((sys i).degree j + 1)) := fun _i => Classical.decEq _
    ∃ (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α)) (y : ∀ i, ℕ → U i → ℂ),
      (∀ i t, y i t none = 1) ∧
      (∀ i t (j : Σ j : J i, Fin ((sys i).degree j + 1)), HasSum
        (term (V (q i ^ j.2.val) (g i j.1)) (embed (α ^ (q i ^ t)))) (y i t (some j))) ∧
      (∀ i s n, y i (s i) = ((M i n).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s)).mulVec
        (y i (s i + n))) ∧
      (∀ i s n, IsUnit ((M i n).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s))) ∧
      (∀ i, M i 0 = 1) ∧
      (∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
        rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e) ∧
      ∀ d : I → ℕ, (rayEvaluatedBlockTrajectory M d).det ≠ 0 := by
  let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
  let _ : ∀ i, DecidableEq (T i) := fun i => Classical.decEq (T i)
  let x (i : I) (j : T i) := V (q i ^ j.2.val) (g i j.1)
  exact rayOrbitCocycles q hq α inside x (fun i => (sys i).forcing) (fun i => (sys i).matrix)
    (fun i => (sys i).invertible) (fun i => (sys i).absolutelyConvergent)
    (fun i => (sys i).allowed) (fun i => (sys i).seriesEquation)

end ArticleI.Manuscript
