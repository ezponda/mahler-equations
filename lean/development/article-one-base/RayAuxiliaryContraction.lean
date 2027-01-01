import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The depth difference at a fixed anchor gives exponential
contraction on a whole coordinate box, with one constant for every
coordinate and all later auxiliary degrees. -/

namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem rayShiftedOrbit_contract {I : Type} [Fintype I] (q : I → ℕ)
    (hq : ∀ i, 2 ≤ q i) (k : I → ℕ → ℕ) (monotone : ∀ i, Monotone (k i))
    (E : ℕ) (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (t₀ : ℕ) (ρ : ℝ) (ρpos : 0 < ρ) (ρlt : ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ≥ t₀, ∀ i (x : ℂ), ‖x‖ ≤ ρ →
      ‖x ^ (q i ^ (k i t - k i t₀))‖ ≤ Real.exp (-c * Real.exp t) := by
  let C := 1 + ∑ i, (q i : ℝ) ^ (k i t₀ + E)
  have qpos (i : I) : 0 < (q i : ℝ) := by exact_mod_cast (show 0 < q i by have := hq i; omega)
  have qp (i : I) : 1 < (q i : ℝ) := by exact_mod_cast (show 1 < q i by have := hq i; omega)
  have Cpos : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => (pow_pos (qpos i) _).le)
  refine ⟨-Real.log ρ / C, div_pos (neg_pos.mpr (Real.log_neg ρpos ρlt)) Cpos, ?_⟩
  intro t ht i x hx
  let d := k i t - k i t₀
  have shift : d + (k i t₀ + E) = k i t + E := by rw [← Nat.add_assoc, Nat.sub_add_cancel (monotone i ht)]
  have logpos : 0 < Real.log (q i : ℝ) := Real.log_pos (qp i)
  have low : (t : ℝ) ≤ ((k i t : ℝ) + E) * Real.log (q i : ℝ) := by
    apply (div_le_iff₀ logpos).1
    have := (abs_le.1 (error t i)).1
    linarith
  have floorBound : Real.exp t ≤ (q i : ℝ)^d * C := by
    calc
      _ ≤ Real.exp (((k i t : ℝ) + E) * Real.log (q i : ℝ)) := Real.exp_le_exp.mpr low
      _ = (q i : ℝ)^(k i t + E) := by
        rw [← Nat.cast_add, ← Real.log_pow, Real.exp_log (pow_pos (qpos i) _)]
      _ = (q i : ℝ)^d * (q i : ℝ)^(k i t₀ + E) := by rw [← pow_add, shift]
      _ ≤ (q i : ℝ)^d * C := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (qpos i).le _)
        exact (Finset.single_le_sum (f := fun j => (q j : ℝ)^(k j t₀+E))
          (fun j _ => (pow_pos (qpos j) _).le) (Finset.mem_univ i)).trans (by dsimp [C]; linarith)
  have rate : Real.exp t / C ≤ (q i : ℝ)^d := (div_le_iff₀ Cpos).2 floorBound
  rw [norm_pow]
  calc
    _ ≤ ρ ^ (q i ^ d) := pow_le_pow_left₀ (norm_nonneg _) hx _
    _ = Real.exp (((q i : ℝ)^d) * Real.log ρ) := by
      rw [← Nat.cast_pow, ← Real.log_pow, Real.exp_log (pow_pos ρpos _)]
    _ ≤ Real.exp ((Real.exp t / C) * Real.log ρ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right rate (Real.log_neg ρpos ρlt).le)
    _ = _ := by
      congr 1
      ring

end ArticleI.Manuscript
