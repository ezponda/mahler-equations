import Core.Val249
noncomputable section
namespace II250
open scoped Classical
open II175 Finset
variable {C : Type} [Field C] {q p m n t : ℕ} {x : Cˣ}
def trace (q : ℕ) (x : Cˣ) (t : ℕ) (f : Cˣ → ℚ) (z : Cˣ) :=
  ∑ i ∈ range t, f (x^(q^i)*z)
def clean (q : ℕ) (x : Cˣ) (t : ℕ) (f : Cˣ → ℚ) :=
  ∀ i < t, ∀ z : Cˣ, z ≠ 1 → (∃ h : ℕ, z^(q^h) = 1) → f (x^(q^i)*z) = 0
theorem shift (hx : Period q x t) (u : Cˣ → ℚ) (z : Cˣ) :
    (∑ i ∈ range t, u ((x^(q^i)*z)^q)) = trace q x t u (z^q) := by
  have H := sum_range_sub (fun i => u (x^(q^i)*z^q)) t
  simp only [hx.2,pow_zero,pow_one,sub_self,sum_sub_distrib,sub_eq_zero] at H
  simp only [mul_pow,← pow_mul,← pow_succ]
  exact H
theorem path (hx : Period q x t) (A B : Cˣ → ℚ)
    (ca : clean q (x^m) t A) (cb : clean q (x^n) t B)
    (u : Cˣ →₀ ℚ) (eq : ∀ y, A (y^m) - B (y^n) = u (y^q) - u y)
    (z : Cˣ) (hz : ∃ h : ℕ, z^(q^h) = 1) :
    trace q x t u (z^q) - trace q x t u z =
      (if z^m = 1 then trace q (x^m) t A 1 else 0) -
      (if z^n = 1 then trace q (x^n) t B 1 else 0) := by
  have step (a : ℕ) (F : Cˣ → ℚ) (c : clean q (x^a) t F) :
      (∑ i ∈ range t, F ((x^(q^i)*z)^a)) =
        if z^a = 1 then trace q (x^a) t F 1 else 0 := by
    have E (i : ℕ) : (x^(q^i)*z)^a = (x^a)^(q^i)*z^a := by rw [mul_pow,← pow_mul,mul_comm _ a,pow_mul]
    simp only [E]
    split
    · next e => simp [trace,e]
    next e =>
      apply sum_eq_zero
      intro i hi
      obtain ⟨h,hh⟩ := hz
      exact c i (mem_range.mp hi) _ e ⟨h,by rw [← pow_mul,mul_comm,pow_mul,hh,one_pow]⟩
  rw [← shift hx,← step m A ca,← step n B cb]
  unfold trace
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (eq _).symm
end II250
