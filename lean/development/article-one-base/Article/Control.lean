import Std
/-! Divergence control for the bad right hand side. Coefficients in Nat
are exact. Twice the nth summand at 1/2 is 2 * coeff n / 2^n. -/
namespace Article.Control

def rhs : Nat → Nat
  | 0 => 0
  | n+1 => 2^n

def coeff (n : Nat) : Nat :=
  if _h : 0 < n ∧ 2 ∣ n then rhs n + coeff (n/2) else rhs n
termination_by n
decreasing_by exact Nat.div_lt_self _h.1 (by decide)

theorem equation (n : Nat) :
    coeff n = rhs n + (if 2 ∣ n then coeff (n/2) else 0) := by
  cases n with
  | zero => simp [coeff,rhs]
  | succ n =>
    rw [coeff]
    split <;> split <;> grind

theorem rhsEquation (n : Nat) :
    rhs (n+1) = 2 * rhs n + (if n = 0 then 1 else 0) := by
  cases n <;> simp [rhs,Nat.pow_succ']

theorem notNull : ¬ (∃ N, ∀ n ≥ N, 2 * coeff n < 2^n) := by
  rintro ⟨N,h⟩
  have hn := h (N+1) (by omega)
  rw [equation,rhs,Nat.pow_succ' (n := N)] at hn
  omega
end Article.Control
