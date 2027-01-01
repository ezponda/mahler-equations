import trust.Interfaces

/-!
# Input (b) as printed, from the Baker interface

`InputB104.inputB` states Article I's input (b) (`|Λ| ≥ B^{-C}` for a linear form `Λ` in the
logarithms of distinct primes with integer coefficients bounded by `B ≥ 2`) and proves it directly
from `Matveev.matveev_real`. This module proves the same statement (copied verbatim) from
`CandidateTrust.BakerInterface`, without the Matveev library: `inputB_of_baker` is CONDITIONAL on
`BakerInterface`. The identity of the two statements is checked in `trust.Bridges`.

Proof: with `A, X` from the interface for the set `S` of the primes, take `T = max (max X 1) B` and
`C = A + A (1 + log (max X 1)) / log 2`.
-/

namespace CandidateTrust.InputB
open Real Finset

/-- **CONDITIONAL on `BakerInterface`.** Input (b) of Article I, as stated in `InputB104.inputB`. -/
theorem inputB_of_baker (baker : CandidateTrust.BakerInterface)
    {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p) :
    ∃ C : ℝ, ∀ (b : Fin k → ℤ) (B : ℝ), 2 ≤ B → (∀ i, |(b i : ℝ)| ≤ B) →
      (∑ i, (b i : ℝ) * log (p i)) ≠ 0 →
      B ^ (-C) ≤ |∑ i, (b i : ℝ) * log (p i)| := by
  classical
  let S : Finset ℕ := univ.image p
  have hs : ∀ i ∈ S, 2 ≤ i := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact (hp j).two_le
  obtain ⟨A, X, hA, logs⟩ := baker S hs
  set X' : ℝ := max X 1 with hX'
  have X'1 : 1 ≤ X' := le_max_right _ _
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have l2' : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have lX' : 0 ≤ log X' := log_nonneg X'1
  refine ⟨A + A * (1 + log X') / log 2, fun b B hB hb hne => ?_⟩
  have B0 : 0 < B := by linarith
  set T : ℝ := max X' B with hT
  have T0 : 0 < T := lt_of_lt_of_le B0 (le_max_right _ _)
  let v : ℕ → ℤ := fun s => if h : ∃ i, p i = s then b h.choose else 0
  have hv : ∀ i, v (p i) = b i := by
    intro i
    have h : ∃ j, p j = p i := ⟨i, rfl⟩
    simp only [v, dite_eq_left h]
    exact congrArg b (hd h.choose_spec)
  have hu : ∀ s : S, |((v s.val : ℤ) : ℝ)| ≤ T / log 2 := by
    intro s
    have h1 : |((v s.val : ℤ) : ℝ)| ≤ B := by
      simp only [v]
      split_ifs with h
      · exact hb _
      · simp only [Int.cast_zero, abs_zero]
        exact B0.le
    have h2 : T ≤ T / log 2 := by
      rw [le_div_iff₀ l2]
      nlinarith
    exact h1.trans ((le_max_right _ _).trans h2)
  have hsum : (∑ s : S, ((v s.val : ℤ) : ℝ) * log (s.val : ℝ)) = ∑ i, (b i : ℝ) * log (p i) := by
    rw [Finset.sum_coe_sort S (fun s => (v s : ℝ) * log (s : ℝ))]
    rw [Finset.sum_image hd.injOn]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv]
  have hXT : X ≤ T := (le_max_left X 1).trans (le_max_left _ _)
  have bound := logs T hXT (fun s : S => v s.val) hu (by rw [hsum]; exact hne)
  rw [hsum] at bound
  refine le_trans ?_ bound
  rw [Real.rpow_def_of_pos B0]
  apply Real.exp_le_exp.mpr
  have hlogT : log T ≤ log X' + log B := by
    rw [← Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos X'1)) B0.ne']
    apply Real.log_le_log T0
    exact max_le (le_mul_of_one_le_right (by linarith) (by linarith))
      (le_mul_of_one_le_left B0.le X'1)
  have hr : 1 ≤ log B / log 2 := by
    rw [le_div_iff₀ l2, one_mul]
    exact Real.log_le_log (by norm_num) hB
  have e : (A + A * (1 + log X') / log 2) * log B
      = A * log B + A * (1 + log X') * (log B / log 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have key : A * (1 + log T) ≤ (A + A * (1 + log X') / log 2) * log B := by
    rw [e]
    have h0 : 0 ≤ A * (1 + log X') := mul_nonneg hA (by linarith)
    have h3 := mul_le_mul_of_nonneg_left hr h0
    nlinarith [mul_le_mul_of_nonneg_left hlogT hA]
  have e2 : log B * -(A + A * (1 + log X') / log 2) = -((A + A * (1 + log X') / log 2) * log B) := by
    ring
  linarith

end CandidateTrust.InputB
