import ArticleOne.I4BaseSlice
import Mathlib.Algebra.Group.AddChar

noncomputable section

namespace I4Base.Norm

open Finset MvPolynomial
open scoped Classical

variable {σ F G : Type} [DecidableEq σ] [Field F]
  [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The polynomial obtained by weighting each residue slice by its character. -/
def weightedSlices (χ : (σ →₀ ℕ) →+ G) (ψ : AddChar G F) (D : MvPolynomial σ F) :
    MvPolynomial σ F :=
  ∑ r : G, C (ψ r) * slice χ r D

theorem weightedSlices_coeff (χ : (σ →₀ ℕ) →+ G) (ψ : AddChar G F)
    (D : MvPolynomial σ F) (a : σ →₀ ℕ) :
    (weightedSlices χ ψ D).coeff a = ψ (χ a) * D.coeff a := by
  classical
  rw [weightedSlices, coeff_sum]
  simp only [coeff_C_mul, sliceCoeff]
  rw [sum_eq_single (χ a)]
  · simp
  · intro r _ ne
    simp [Ne.symm ne]
  · simp

private def characterMatrix (ψ : G → AddChar G F) : Matrix G G (MvPolynomial σ F) :=
  Matrix.of fun i j => C (ψ i j)

private theorem characterMatrix_mul (χ : (σ →₀ ℕ) →+ G) (ψ : G → AddChar G F)
    (D : MvPolynomial σ F) :
    characterMatrix ψ * mat χ D =
      Matrix.diagonal (fun i => weightedSlices χ (ψ i) D) * characterMatrix ψ := by
  classical
  ext i j : 1
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  rw [mul_comm (weightedSlices χ (ψ i) D)]
  apply MvPolynomial.ext
  intro a
  simp only [characterMatrix, Matrix.of_apply, coeff_sum, mat, coeff_C_mul, sliceCoeff,
    weightedSlices_coeff]
  rw [sum_eq_single (χ a + j)]
  · simp [AddChar.map_add_eq_mul]
    ac_rfl
  · intro r _ ne
    have h : χ a ≠ r - j := fun eq => ne (by rw [eq, sub_add_cancel])
    simp [h]
  · simp

omit [DecidableEq σ] in
private theorem characterMatrix_det_ne_zero (ψ : G ↪ AddChar G F)
    (hcard : (Fintype.card G : F) ≠ 0) :
    (characterMatrix ψ : Matrix G G (MvPolynomial σ F)).det ≠ 0 := by
  classical
  let inverseWeights : Matrix G G (MvPolynomial σ F) := Matrix.of fun i j => C (ψ j (-i))
  have eq : characterMatrix ψ * inverseWeights =
      Matrix.diagonal fun _ => C (Fintype.card G : F) := by
    ext i j : 1
    simp only [Matrix.mul_apply, characterMatrix, inverseWeights, Matrix.of_apply,
      ← map_mul, ← map_sum, ← AddChar.sub_apply, AddChar.sum_eq_ite]
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.diagonal, h, sub_ne_zero.mpr (ψ.injective.ne h)]
  have nz : (Matrix.diagonal (fun _ : G => C (Fintype.card G : F)) :
      Matrix G G (MvPolynomial σ F)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => C_eq_zero.not.mpr hcard
  intro h
  apply nz
  rw [← eq, Matrix.det_mul, h, zero_mul]

/-- A full set of distinct characters diagonalizes the residue matrix. -/
theorem det_eq_prod_weightedSlices (χ : (σ →₀ ℕ) →+ G) (ψ : G ↪ AddChar G F)
    (hcard : (Fintype.card G : F) ≠ 0)
    (D : MvPolynomial σ F) : (mat χ D).det = ∏ i : G, weightedSlices χ (ψ i) D := by
  classical
  have eq := congrArg Matrix.det (characterMatrix_mul χ ψ D)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm _ (characterMatrix ψ).det] at eq
  exact mul_left_cancel₀ (characterMatrix_det_ne_zero ψ hcard) eq

end I4Base.Norm
