import Mixed.Definitions
namespace Mixed
open Lean.Grind
variable {R : Type} [CommRing R]

theorem undo (f : Nat → R) (m : Nat) (h : ∀ i, i < m → diff f i = 0) :
    ∀ i, i < m → f i = 0 := by
  intro i hi
  induction i with
  | zero => exact h 0 hi
  | succ i ih =>
    have e := h (i+1) hi
    rw [diff, ih (by omega)] at e
    grind

theorem undoPow (n : Nat) (f : Nat → R) (m : Nat)
    (h : ∀ i, i < m → diffPow n f i = 0) : ∀ i, i < m → f i = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (undo (diffPow n f) m h)

theorem padded (a : List R) (h : ∀ i, i < a.length → coeff a i = 0) :
    ∀ i, coeff a i = 0 := by
  intro i
  by_cases e : i < a.length
  · exact h i e
  · simp [coeff, List.getElem?_eq_none (by omega : a.length ≤ i)]

theorem powZero (n : Nat) (f : Nat → R) (h : ∀ i, f i = 0) :
    ∀ i, diffPow n f i = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i
    cases i <;> simp only [diffPow, diff, ih] <;> grind

theorem degree (b : List R) : ∀ i, b.length ≤ i → reflectPoly b i = 0 := by
  induction b with
  | nil => intros; rfl
  | cons a t ih =>
    intro i hi
    simp only [List.length_cons] at hi
    cases i with
    | zero => omega
    | succ i =>
      simp only [reflectPoly, diff, ih i (by omega), ih (i+1) (by omega)]
      have e : coeff [a] (i+1) = 0 := by simp [coeff]
      rw [e]
      grind

theorem reflectZero (b : List R) (h : ∀ i, reflectPoly b i = 0) :
    ∀ x ∈ b, x = 0 := by
  induction b with
  | nil => simp
  | cons a t ih =>
    have step (i : Nat) : reflectPoly t (i+1) = reflectPoly t i := by
      have e := h (i+1)
      have z : coeff [a] (i+1) = 0 := by simp [coeff]
      simp only [reflectPoly, z, diff] at e
      grind
    have same (i : Nat) : reflectPoly t i = reflectPoly t 0 := by
      induction i with
      | zero => rfl
      | succ i hi => exact (step i).trans hi
    have ht (i : Nat) : reflectPoly t i = 0 :=
      (same i).trans ((same t.length).symm.trans (degree t _ (Nat.le_refl _)))
    have e := h 0
    simp only [reflectPoly, diff, ht, show coeff [a] 0 = a by rfl] at e
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · grind
    · exact ih ht x hx
end Mixed
