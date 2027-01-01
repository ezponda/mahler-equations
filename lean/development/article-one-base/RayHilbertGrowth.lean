import Mathlib.Algebra.Order.Ring.Nat

/-! Comparing rectangular Hilbert functions gives a bound for the
exponent of polynomial growth, including exponent zero. -/
namespace ArticleI.Manuscript

set_option autoImplicit false

theorem rayHilbertExponent {r t C M : ℕ}
    (bounds : ∀ H : ℕ, (H+1)^r ≤ M * (C*H+1)^t) : r ≤ t := by
  by_contra! less
  let H := M * (C+1)^t
  let n := H + 1
  have one : 0 < n := Nat.succ_pos H
  have below : C*H+1 ≤ (C+1)*n := by
    change C*H+1 ≤ (C+1)*(H+1)
    rw [Nat.add_mul, Nat.mul_add C]
    omega
  have first : n^(t+1) ≤ n^r := Nat.pow_le_pow_right one (by omega)
  have last : M * (C*H+1)^t ≤ H*n^t := by
    calc
      _ ≤ M * ((C+1)*n)^t := Nat.mul_le_mul_left M (Nat.pow_le_pow_left below t)
      _ = H*n^t := by rw [mul_pow, mul_assoc]
  have cancel : n^t*n ≤ n^t*H := by
    simpa only [pow_succ, Nat.mul_comm H] using first.trans ((bounds H).trans last)
  have impossible : n ≤ H := Nat.le_of_mul_le_mul_left cancel (Nat.pow_pos one)
  exact Nat.not_succ_le_self H impossible

end ArticleI.Manuscript
