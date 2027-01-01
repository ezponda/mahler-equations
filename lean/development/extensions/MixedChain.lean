import Mathlib

/-!
# Back substitution for the mixed chain (Paper II, mixed:back)

Indices start at zero. A list of length r is represented by the first r
entries of a sequence. Only chain equations inside the prefix are used.
The cleared identity works even with zero divisors. For the actual row
we supply an inverse of its diagonal operator only.
-/

set_option autoImplicit false

namespace BetaII.MixedChain

open Finset

variable {R : Type*} [CommRing R]

/-- Input to the next equation after k terms have been consumed. -/
def input (V θ : R) (U : ℕ → R) : ℕ → R
  | 0 => θ
  | k + 1 => V * U k

/-- The coefficient of the next chain entry at target symbol x. -/
def coeff (T : ℕ → R) (x : R) (k : ℕ) : R :=
  ∏ h ∈ range k, (x - T h)

/-- Telescoping before division by the target diagonal. -/
theorem cleared (V θ x : R) (T U : ℕ → R) (k : ℕ)
    (chain : ∀ j < k, (1 - V * T j) * U j = input V θ U j) :
    θ = (1 - V * x) * (∑ j ∈ range k, coeff T x j * U j) +
      coeff T x k * input V θ U k := by
  induction k with
  | zero => simp [coeff, input]
  | succ k ih =>
    have step : coeff T x (k + 1) = coeff T x k * (x - T k) := by
      unfold coeff
      rw [prod_range_succ]
    refine (ih (fun j hj => chain j (Nat.lt_succ_of_lt hj))).trans ?_
    rw [sum_range_succ, step, ← chain k (Nat.lt_succ_self k)]
    simp only [input]
    ring

/-- With D inverse to the target diagonal, the residual term for k > 0
is the prefix product times D times V times the last chain entry. -/
theorem withRemainder (V θ x D : R) (T U : ℕ → R) (k : ℕ)
    (inv : D * (1 - V * x) = 1)
    (chain : ∀ j < k, (1 - V * T j) * U j = input V θ U j) :
    D * θ = (∑ j ∈ range k, coeff T x j * U j) +
      D * (coeff T x k * input V θ U k) := by
  refine (congrArg (fun y : R => D * y) (cleared V θ x T U k chain)).trans ?_
  rw [mul_add, ← mul_assoc, inv, one_mul]

/-- Row i of mixed:back. Earlier copies of T i may already kill the
remainder. The factor at i always does so. -/
theorem mixedBack (V θ D : R) (T U : ℕ → R) (i : ℕ)
    (inv : D * (1 - V * T i) = 1)
    (chain : ∀ j < i + 1, (1 - V * T j) * U j = input V θ U j) :
    D * θ = ∑ j ∈ range (i + 1), (∏ h ∈ range j, (T i - T h)) * U j := by
  have kill : coeff T (T i) (i + 1) = 0 := by
    unfold coeff
    rw [prod_range_succ, sub_self, mul_zero]
  have h := withRemainder V θ (T i) D T U (i + 1) inv chain
  rw [kill, zero_mul, mul_zero, add_zero] at h
  exact h

end BetaII.MixedChain
