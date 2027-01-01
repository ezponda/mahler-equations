import Core.Apps204

/-!
# A nonzero weight at each label is not enough

Article II, Section 1, the paragraph after the Main Theorem, and Example 1.3 (`ex:paths`). In the pivot condition (1.3)
the vertex may depend on the level `i`, but at a given level it serves every label `n`. The text says that a nonzero
weight chosen separately at each label does not suffice, and gives Example 1.3: `q = 2`, `ℓ = 3`,
`A = (1 - z)(1 - 3z)`, `B = 1 - 27z`, `D = 1`, `(v, w) = (1, 0)`, `α = 1/3` (`II178.data13`).

* `vertex_at_each_label`: for each level `i` and each odd `n` one of the two vertices has a nonzero weight at
  `α^(2^i n)`.
* `pivot_fails`: (1.3) fails, at level zero: the short weight vanishes at `α` and the long weight at `α³`.
* `pivot_at_endpoint`: (1.3) holds at the point `α⁶`.
* `example_1_3`: these three facts, and the values at the labels `1` and `3` have transcendence degree one.

`example_1_3` uses the commutative algebra of OpenAI's library through Theorem A.1. No other external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Example13
open II106 II178 Polynomial

local instance primeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {K : Type} [Field K] [CharZero K]

theorem mul_third_pow (k m : ℕ) : (3 : K) ^ k * (1 / 3) ^ m = 1 ↔ m = k := by
  rw [one_div, inv_pow, mul_inv_eq_one₀ (pow_ne_zero m three_ne_zero)]
  constructor
  · intro h
    have h1 : 3 ^ k = 3 ^ m := by exact_mod_cast h
    exact (Nat.pow_right_injective (by decide : 2 ≤ 3) h1).symm
  · rintro rfl
    rfl

theorem short_eval (m : ℕ) : (weight data13 () ((1, 0) : K × K) 1).eval ((1 / 3) ^ m) = 0 ↔ m = 0 ∨ m = 1 := by
  have h0 := mul_third_pow (K := K) 0 m
  have h1 := mul_third_pow (K := K) 1 m
  rw [pow_zero, one_mul] at h0
  rw [pow_one] at h1
  rw [A13, eval_mul, eval_sub, eval_sub, eval_mul, eval_one, eval_X, eval_ofNat, mul_eq_zero, sub_eq_zero,
    sub_eq_zero, eq_comm, h0, @eq_comm K 1, h1]

theorem long_eval (m : ℕ) : (weight data13 () ((1, 0) : K × K) 3).eval ((1 / 3) ^ m) = 0 ↔ m = 3 := by
  have h3 := mul_third_pow (K := K) 3 m
  rw [show (3 : K) ^ 3 = 27 by norm_num] at h3
  rw [B13, eval_sub, eval_mul, eval_one, eval_X, eval_ofNat, sub_eq_zero, eq_comm, h3]

/-- The letters are `1` and `3`. -/
theorem letters (d : ℕ) : d ∈ alphabet data13 () ↔ d = 1 ∨ d = 3 := by
  simp [alphabet, data13, II177.exampleData]

theorem short_vertex : vertex data13 () ((1, 0) : K × K) 1 := by
  refine ⟨(letters 1).mpr (Or.inl rfl), fun h => ?_, fun n => -Real.log n, fun a b ha hb => ?_, fun e he _ ne => ?_⟩
  · have h1 := (short_eval (K := K) 2).mp (by rw [h, eval_zero])
    omega
  · dsimp only
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), neg_add]
  · obtain rfl := ((letters e).mp he).resolve_left ne
    exact neg_lt_neg (Real.log_lt_log (by simp) (by norm_num))

theorem long_vertex : vertex data13 () ((1, 0) : K × K) 3 := by
  refine ⟨(letters 3).mpr (Or.inr rfl), fun h => ?_, fun n => Real.log n, fun a b ha hb => ?_, fun e he _ ne => ?_⟩
  · have h1 := (long_eval (K := K) 2).mp (by rw [h, eval_zero])
    omega
  · dsimp only
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  · obtain rfl := ((letters e).mp he).resolve_right ne
    exact Real.log_lt_log (by simp) (by norm_num)

/-- At every level and every label prime to `2` a vertex with a nonzero weight exists, if it may depend on the label. -/
theorem vertex_at_each_label (i n : ℕ) (hn : 0 < n) : ∃ d, vertex data13 () ((1, 0) : K × K) d ∧
    (weight data13 () ((1, 0) : K × K) d).eval ((1 / 3) ^ (2 ^ i * n)) ≠ 0 := by
  have h0 : 0 < 2 ^ i * n := Nat.mul_pos (pow_pos two_pos i) hn
  by_cases h : 2 ^ i * n = 1
  · refine ⟨3, long_vertex, fun e => ?_⟩
    have h1 := (long_eval _).mp e
    omega
  · refine ⟨1, short_vertex, fun e => ?_⟩
    have h1 := (short_eval _).mp e
    omega

/-- (1.3) fails at `α = 1/3`: at level zero the vertex `1` fails for `n = 1` and the vertex `3` for `n = 3`. -/
theorem pivot_fails {N : Unit → Set (K × K)} (h : ((1, 0) : K × K) ∈ N ()) :
    ¬ pivot data13 N (1 / 3) 0 ⟨(), ⟨(1, 0), h⟩⟩ := by
  intro H
  obtain ⟨d, hd, hn⟩ := H 0
  rcases (letters d).mp hd.1 with rfl | rfl
  · exact hn 1 one_pos (by decide) ((short_eval _).mpr (Or.inr (by norm_num)))
  · exact hn 3 (by decide) (by decide) ((long_eval _).mpr (by norm_num))

/-- (1.3) holds at the point `α⁶`, with the long weight. -/
theorem pivot_at_endpoint {N : Unit → Set (K × K)} (h : ((1, 0) : K × K) ∈ N ()) :
    pivot data13 N ((1 / 3) ^ 6) 0 ⟨(), ⟨(1, 0), h⟩⟩ := by
  intro i
  refine ⟨3, long_vertex, fun n _ _ e => ?_⟩
  rw [← pow_mul] at e
  have h1 := (long_eval _).mp e
  omega

/-- **Example 1.3** (label `ex:paths`) and the sentence before it. At the node `(1, 0)` and `α = 1/3` every label at every
level has a vertex with a nonzero weight, (1.3) fails, it holds at `α⁶`, and `F(α)`, `F(α³)` have transcendence degree
exactly one. `F` is the solution of the scalar equation with input `z/(1 - z)`.

Uses: OpenAI library (through Theorem A.1). -/
theorem example_1_3 [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ] (j : K →+* PadicAlgCl 3)
    (F : PowerSeries K) (hF : II177.scalar 2 3 1 (by decide) ((1 - X) * (1 - 3 * X)) (1 - 27 * X) F) :
    (∀ i n : ℕ, 0 < n → Nat.Coprime n 2 → ∃ d, vertex data13 () ((1, 0) : K × K) d ∧
      (weight data13 () ((1, 0) : K × K) d).eval ((1 / 3) ^ (2 ^ i * n)) ≠ 0) ∧
    ¬ pivot data13 (fun _ => {((1, 0) : K × K)}) (1 / 3) 0 ⟨(), ⟨(1, 0), rfl⟩⟩ ∧
    pivot data13 (fun _ => {((1, 0) : K × K)}) ((1 / 3) ^ 6) 0 ⟨(), ⟨(1, 0), rfl⟩⟩ ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range
      ![II177.value ((1 : K) / 3) F 1 0, II177.value ((1 : K) / 3) F 3 0])) = 1 :=
  ⟨fun i n hn _ => vertex_at_each_label i n hn, pivot_fails rfl, pivot_at_endpoint rfl,
    collision204 (C := AlgebraicClosure (ZMod 3)) j F hF⟩

end CandidateII.Joint.Example13
