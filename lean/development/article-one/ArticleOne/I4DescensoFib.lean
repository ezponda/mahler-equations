import ArticleOne.I4DescensoScale
import Mathlib.Tactic.FieldSimp
namespace I4Descenso.Fib
open Finset
noncomputable section

/-- Row i denotes odd part 2i+1, column j denotes exponent j.
The even indicator is zero in column 0. -/
def evenPart (c : ℕ → ℕ → ℤ) (i j : ℕ) := if j = 0 then 0 else c i j

def delta (c : ℕ → ℕ → ℤ) (i j : ℕ) := c i (j+1) - evenPart c i j

/-- A common bounding box for both supports. -/
def Short (c : ℕ → ℕ → ℤ) : Prop :=
  ∃ N : ℕ, (∀ i ≥ N, c i 0 = 0) ∧ ∀ i j, N ≤ i ∨ N ≤ j → delta c i j = 0

def Tails (c : ℕ → ℕ → ℤ) : Prop :=
  ∃ N : ℕ, (∀ i ≥ N, ∀ j, c i j = 0) ∧ ∀ i j, N ≤ j → c i j = c i N

theorem finiteChanges (c : ℕ → ℕ → ℤ) : Short c ↔ Tails c := by
  constructor
  · rintro ⟨N,odd,change⟩
    refine ⟨N+1,?_,?_⟩
    · intro i hi j
      induction j with
      | zero => exact odd i (by omega)
      | succ j ih =>
        have h := sub_eq_zero.mp (change i j (.inl (by omega)))
        simpa [evenPart,ih] using h
    · intro i j hj
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        have h := sub_eq_zero.mp (change i j (.inr (by omega)))
        simpa [evenPart,show j ≠ 0 by omega,ih] using h
  · rintro ⟨N,rows,tail⟩
    refine ⟨N+1,fun i hi => rows i (by omega) 0,?_⟩
    intro i j h
    rcases h with hi|hj
    · simp [delta,evenPart,rows i (by omega)]
    · simp [delta,evenPart,show j ≠ 0 by omega,tail i (j+1) (by omega),tail i j (by omega)]

/-- Finite Abel summation on each chain. The last boundary term
is essential for an infinite tail before taking the limit. -/
theorem telescope (c : ℕ → ℕ → ℤ) (h : ℕ → ℝ) (i n : ℕ) :
    ∑ j ∈ range n, (c i (j+1) : ℝ) * (h (j+1) - h (j+2)) =
      (∑ j ∈ range n, (delta c i j : ℝ) * h (j+1)) - (evenPart c i n : ℝ)*h (n+1) := by
  induction n with
  | zero => simp [evenPart]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    simp only [delta,Int.cast_sub,evenPart,Nat.succ_ne_zero,ite_false]
    ring

theorem evenSeed (x : ℝ) (hx : 0 < x) (lt : x < 1) :
    x/(1-x) - x^2/(1-x^2) = x/(1-x^2) := by
  have a : 1-x ≠ 0 := by linarith
  have b : 1-x^2 ≠ 0 := by nlinarith
  field_simp
  ring

theorem conjugate (s y : ℝ) (hy : 1 < y) :
    (-s)/(y⁻¹-1) = s/(y-1)+s := by
  have a : y ≠ 0 := by linarith
  have b : y-1 ≠ 0 := by linarith
  have d : 1-y ≠ 0 := by linarith
  rw [inv_eq_one_div, div_sub_one a]
  field_simp
  ring
end
end I4Descenso.Fib
