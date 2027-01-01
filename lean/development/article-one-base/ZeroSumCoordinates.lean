import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi

/-! Coordinate bases on the rational hyperplane of tuples with sum zero. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

/-- Rational tuples with zero total, including the zero tuple. -/
def zeroSumTuples (n : ℕ) : Submodule ℚ (Fin (n+1) → ℚ) where
  carrier := {x | ∑ j, x j = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (∑ j, x j) = 0 at hx
    change (∑ j, y j) = 0 at hy
    change ∑ j, (x j + y j) = 0
    rw [sum_add_distrib, hx, hy, add_zero]
  smul_mem' c x hx := by
    change (∑ j, x j) = 0 at hx
    change ∑ j, c * x j = 0
    rw [← mul_sum, hx, mul_zero]

/-- Every deletion gives a coordinate basis. The missing coordinate
is recovered as minus the sum of the retained coordinates. -/
def readZeroSum {n : ℕ} (a : Fin (n+1)) :
    zeroSumTuples n ≃ₗ[ℚ] (Fin n → ℚ) where
  toFun x j := x.val (a.succAbove j)
  invFun x := ⟨a.insertNth (-(∑ j, x j)) x, by
    change (∑ j, a.insertNth (-(∑ k, x k)) x j) = 0
    rw [Fin.sum_univ_succAbove _ a]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    refine a.succAboveCases ?_ (fun k => ?_) j
    · have hx : (∑ k, x.val k) = 0 := x.property
      rw [Fin.sum_univ_succAbove _ a] at hx
      simp only [Fin.insertNth_apply_same]
      exact neg_eq_of_add_eq_zero_right (by rw [add_comm]; exact hx)
    · simp
  right_inv x := by funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In the reference chart omitting the last coordinate, the full
family of remaining coordinate forms at another place is invertible. -/
def omittedCoordinateForms {n : ℕ} (a : Fin (n+1)) :
    (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
  (readZeroSum (Fin.last n)).symm.trans (readZeroSum a)

theorem omittedCoordinateForms_apply {n : ℕ} (a : Fin (n+1))
    (x : zeroSumTuples n) (j : Fin n) :
    omittedCoordinateForms a (fun k => x.val k.castSucc) j = x.val (a.succAbove j) := by
  have ref : (fun k => x.val k.castSucc) = readZeroSum (Fin.last n) x := by
    funext k
    change x.val k.castSucc = x.val ((Fin.last n).succAbove k)
    rw [Fin.succAbove_last]
  rw [ref, omittedCoordinateForms, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

end ArticleI.Manuscript
