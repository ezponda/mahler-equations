import ArticleOne.BSize
noncomputable section
namespace I6B
open ArticleI Real
open scoped Classical
variable {k d H B T J F r : ℕ}

theorem log_front (k d H B : ℕ) :
    Real.log (front k d H (2^B)) =
      k * Real.log (d+1 : ℝ) + Real.log (H+1 : ℝ) + B * Real.log 2 := by
  simp only [front,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,add_assoc]

theorem budget_upper {x : ℕ} (px : 2 ≤ x) {c : ℕ}
    (hk : k ≤ c*x^r) (hd : d ≤ c*x^r) (hh : H+1 ≤ 2^(c*x))
    (h1 : d+1 ≤ x^c) (hr : 1 ≤ r)
    {A : ℝ} (pa : 0 ≤ A) {s : ℕ} (h2 : 1+k*(A*(T : ℝ)^s) ≤ (x : ℝ)^c)
    (pf : 0 < F) :
    budget k d H (2^(J/F+1)) T s A ≤
      (J : ℝ)/F * Real.log 2 +
      (10*((c : ℝ)+1)^2) * (x : ℝ)^r * (1+Real.log x) := by
  have p : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have nn := Real.log_nonneg p
  have f : (0:ℝ) < F := by positivity
  have q : ((J/F : ℕ) : ℝ) ≤ J/(F : ℝ) :=
    (le_div_iff₀ f).mpr (by exact_mod_cast Nat.div_mul_le_self J F)
  have l := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have bx : (x : ℝ) ≤ (x : ℝ)^r := le_self_pow₀ p (by omega)
  have t := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at t
  have a := Real.log_le_log (show (0:ℝ) < d+1 by positivity)
    (show (d : ℝ)+1 ≤ (x : ℝ)^c by exact_mod_cast h1)
  rw [Real.log_pow] at a
  have h := Real.log_le_log (show (0:ℝ) < H+1 by positivity)
    (show (H : ℝ)+1 ≤ (2:ℝ)^(c*x) by exact_mod_cast hh)
  rw [Real.log_pow,Nat.cast_mul] at h
  have h' : Real.log (H+1 : ℝ) ≤ (c : ℝ)*x^r :=
    h.trans (by simpa using mul_le_mul (mul_le_mul_of_nonneg_left bx (Nat.cast_nonneg c)) l2 l (by positivity))
  have a' : (k : ℝ) * Real.log (d+1 : ℝ) ≤ (c : ℝ)*x^r*(c*Real.log x) :=
    mul_le_mul (by exact_mod_cast hk) a (Real.log_nonneg (by simp)) (by positivity)
  have t' : (d : ℝ)*(Real.log (1+k*(A*(T : ℝ)^s))+1) ≤ (c : ℝ)*x^r*(c*Real.log x+1) :=
    mul_le_mul (by exact_mod_cast hd) (add_le_add t le_rfl)
      (by have := Real.log_nonneg (show 1 ≤ 1+k*(A*(T : ℝ)^s) from le_add_of_nonneg_right (by positivity)); positivity)
      (by positivity)
  rw [budget,log_front,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  have z : 1 ≤ (x : ℝ)^r := p.trans bx
  nlinarith only [a',t',h',mul_le_mul_of_nonneg_right q l,l2,z,
    show 0 ≤ (c:ℝ)*x^r by positivity, show 0 ≤ (c:ℝ)^2*x^r by positivity,
    show 0 ≤ (c:ℝ)*x^r*Real.log x by positivity,
    show 0 ≤ (c:ℝ)^2*x^r*Real.log x by positivity,
    show 0 ≤ (x:ℝ)^r*Real.log x by positivity]
end I6B
