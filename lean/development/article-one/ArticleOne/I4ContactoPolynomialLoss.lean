import ArticleOne.I4ContactoBasisScale
open ArticleI Real
namespace I4Contacto
theorem degreeLoss {N H J : ℕ} {B : ℝ} (p : 0 ≤ B)
    (n : N+1 ≤ (2+H)^2) (l : 2*(J+1) ≤ H) (d j : ℕ) :
    ∃ t : ℕ, J*H+j < 2^t ∧
      (N+1:ℝ)*B^(d*t) ≤ (2+(H:ℝ)+j)^(2+2*⌈B⌉₊*d) := by
  obtain ⟨t,a,b⟩ := powerWindow (b:=2) (t:=J*H+j+1) (by decide) (by omega)
  refine ⟨t,a,?_⟩
  have v : 2^t ≤ (2+H+j)^2 := by
    apply b.trans
    nlinarith [Nat.mul_le_mul_right H l]
  have u : (2:ℝ)^t ≤ (2+(H:ℝ)+j)^2 := by exact_mod_cast v
  have c : B ≤ (2:ℝ)^⌈B⌉₊ := (Nat.le_ceil B).trans
    (by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈B⌉₊)).le)
  rw [pow_add]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast (show N+1 ≤ (2+H+j)^2 by nlinarith)
  calc
    _ ≤ ((2:ℝ)^⌈B⌉₊)^(d*t) := pow_le_pow_left₀ p c _
    _ = ((2:ℝ)^t)^(⌈B⌉₊*d) := by rw [← pow_mul,← pow_mul]; ring_nf
    _ ≤ ((2+(H:ℝ)+j)^2)^(⌈B⌉₊*d) := pow_le_pow_left₀ (by positivity) u _
    _ = _ := by rw [← pow_mul,mul_assoc]
