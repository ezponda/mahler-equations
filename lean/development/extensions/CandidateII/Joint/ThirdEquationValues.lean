import CandidateII.Joint.LongMain
import CandidateII.Joint.ThirdEquation
import Core.Special177

/-!
# Example 5.14: the values

Article II, Example 5.14 (`ext:third-test`), last paragraph: at `(v,w) = (1,0)` and `α = 1/2` the values at all
labels prime to three are algebraically independent, for every `j, r, s ≥ 0`.
Uses the commutative algebra of OpenAI's library through Theorem A.1. No other external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Long.ThirdEquation
open Polynomial II106 II177

local instance primeTwo' : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {K : Type} [Field K] [CharZero K]

/-- The equation of Example 5.14 at `(v,w) = (1,0)` has a solution, so the next theorem is not vacuous. -/
theorem exists_solution : ∃ F : Block (nodes ((1, 0) : K × K) (I := Unit)) → Unit → Germ K,
    ∀ b g, solves datum b.1 b.2.val g (F b g) := by
  choose F hF using fun (b : Block (nodes ((1, 0) : K × K) (I := Unit))) (g : Unit) =>
    (II107.unique datum b.1 b.2.val g (by decide)).exists
  exact ⟨F, hF⟩

/-- The long weight at `(1,0)` is positive at the points `(1/2)^n`. -/
theorem long_weight_ne_zero (i : Unit) (n : ℕ) :
    (weight datum i ((1, 0) : K × K) 2).eval (((1 : K) / 2) ^ n) ≠ 0 := by
  have h : weight datum i ((1, 0) : K × K) 2 = 1 + X + X ^ 3 := by
    simp [weight, datum, exampleData, liftInt, liftP]
  rw [h]
  simp only [eval_add, eval_one, eval_X, eval_pow]
  intro e
  have e' : ((1 + ((1 : ℚ) / 2) ^ n + (((1 : ℚ) / 2) ^ n) ^ 3 : ℚ) : K) = 0 := by
    push_cast
    exact e
  have h1 := Rat.cast_eq_zero.mp e'
  have h2 : (0 : ℚ) < 1 + ((1 : ℚ) / 2) ^ n + (((1 : ℚ) / 2) ^ n) ^ 3 := by positivity
  exact h2.ne' h1

/-- **Example 5.14**: for the data `A = B = 1 + X + X³`, `D = A (σU - U)`, `U = X + X² + X³`, `ℓ = 2`, `q = 3`, at
`(v,w) = (1,0)` and `α = 1/2`, the values of all derivatives `(j, r, s)` at all labels prime to three are
algebraically independent over the field `K` of algebraic numbers. By `main_theorem_tests_fail` the Main Theorem
does not apply to these data.

Uses: OpenAI library (through Theorem A.1). -/
theorem example_5_14 [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ]
    (F : Block (nodes ((1, 0) : K × K) (I := Unit)) → Unit → Germ K)
    (eqF : ∀ b g, solves datum b.1 b.2.val g (F b g)) :
    AlgebraicIndependent K (fun z : Index 3 (fun _ : Unit => Unit) (nodes ((1, 0) : K × K)) =>
      II106.valAt (nodes (1, 0)) ((1 : K) / 2) F 0 z) := by
  let j : K →+* PadicAlgCl 2 := (IsAlgClosed.lift : K →ₐ[ℚ] PadicAlgCl 2).toRingHom
  have ev : ‖algebraMap K ℂ ((1 : K) / 2)‖ = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat, norm_div, norm_one, Complex.norm_ofNat]
  refine (conclusions_complex (C := AlgebraicClosure (ZMod 2)) (L := PadicAlgCl 2) (by decide) (by decide)
    datum (third_equation_tests _) j (nodes (1, 0)) ?_ F eqF ((1 : K) / 2) (by rw [ev]; norm_num)
    (by rw [ev]; norm_num)).1
    (longPivot datum (1, 0) _ (by decide) (fun _ => rfl) fun i n _ => long_weight_ne_zero i n)
  rintro i y (rfl : y = (1, 0))
  simp

end CandidateII.Joint.Long.ThirdEquation
