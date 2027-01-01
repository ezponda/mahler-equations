import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-! Simultaneous denominator clearing for all words of bounded length
in a finite field-extension basis. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2900000

theorem rayHilbertNumerators {K E T J S : Type} [Field K] [Field E] [Algebra K E]
    [Fintype J] (x : T → E) (basis : J → E) (j₀ : J) (one : basis j₀ = 1)
    (y : S → E) (D : MvPolynomial T K) (N : S → J → J → MvPolynomial T K)
    (step : ∀ s j, aeval x D * (y s * basis j) = ∑ i, aeval x (N s i j) * basis i)
    (C : ℕ) (Ddeg : D.totalDegree ≤ C) (Ndeg : ∀ s i j, (N s i j).totalDegree ≤ C)
    (w : List S) (n : ℕ) (length : w.length ≤ n) :
    ∃ B : J → MvPolynomial T K, (∀ i, (B i).totalDegree ≤ C*n) ∧
      aeval x D ^ n * (w.map y).prod = ∑ i, aeval x (B i) * basis i := by
  classical
  induction w generalizing n with
  | nil =>
    let B (i : J) := if i = j₀ then D^n else 0
    refine ⟨B, fun i => ?_, ?_⟩
    · by_cases eq : i = j₀
      · rw [show B i = D^n from if_pos eq]
        exact (totalDegree_pow _ _).trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left n Ddeg)
      · rw [show B i = 0 from if_neg eq, totalDegree_zero]
        exact Nat.zero_le _
    · simp only [List.map_nil, List.prod_nil, mul_one, B]
      rw [Finset.sum_eq_single j₀]
      · simp [one]
      · intro i _ ne
        simp [ne]
      · simp
  | cons s w ih =>
    have pos : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) length
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have bound : w.length ≤ m := by simpa using length
    obtain ⟨B, deg, eq⟩ := ih m bound
    let A (i : J) := ∑ j : J, B j * N s i j
    have degA (i : J) : (A i).totalDegree ≤ C*(m+1) := by
      apply totalDegree_finsetSum_le
      intro j _
      calc
        _ ≤ (B j).totalDegree + (N s i j).totalDegree := totalDegree_mul _ _
        _ ≤ C*m+C := Nat.add_le_add (deg j) (Ndeg s i j)
        _ = _ := by rw [Nat.mul_succ]
    refine ⟨A, degA, ?_⟩
    calc
      aeval x D ^ (m+1) * ((s :: w).map y).prod =
          aeval x D * (y s * (aeval x D ^ m * (w.map y).prod)) := by
        simp only [pow_succ, List.map_cons, List.prod_cons]; ring
      _ = aeval x D * (y s * (∑ j, aeval x (B j) * basis j)) := by rw [eq]
      _ = ∑ j, aeval x (B j) * (aeval x D * (y s * basis j)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, aeval x (A i) * basis i := by
        simp only [step, A, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

end ArticleI.Manuscript
