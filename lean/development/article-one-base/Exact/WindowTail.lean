import Exact.Rectangles
import Exact.WindowInteger
import Exact.Transfer

/-! Uniform control of the two infinite tails at an integer reciprocal.
All polynomial costs are measured against the same window radius. -/
noncomputable section
namespace ArticleI
open Filter
variable {b w x M : ℕ} {z : ℕ → ℂ}

theorem windowRoom (hb : 2 ≤ b) (k : ℕ) :
    ∃ N : ℕ, ∀ w ≥ N, 2*(w:ℝ)^k < (b:ℝ)^w ∧
      (w:ℝ)^k * ((w:ℝ)^k * ‖(1/(b:ℂ))‖^(w+1) * tailConstant (1/(b:ℂ)) k) < 1 := by
  let t := ‖1/(b:ℂ)‖
  have ht : t = (b:ℝ)⁻¹ := by simp [t]
  have lt : t < 1 := by
    rw [ht,inv_lt_one_iff₀]
    right
    exact_mod_cast (show 1 < b by omega)
  have bd (j : ℕ) (C : ℝ) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^j*t^n*C < 1 := by
    have e := (tendsto_pow_const_mul_const_pow_of_lt_one j (norm_nonneg _) lt).mul_const C
    rw [zero_mul] at e
    exact e.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((bd k 2).and (bd (k+k) (t*tailConstant (1/(b:ℂ)) k)))
  refine ⟨N,fun w hw => ?_⟩
  obtain ⟨a,d⟩ := hN w hw
  constructor
  · rw [ht,inv_pow, mul_right_comm,← div_eq_mul_inv,div_lt_iff₀ (by
      have : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
      positivity),one_mul,mul_comm] at a
    exact a
  rw [pow_add] at d
  rw [pow_succ]
  convert d using 1
  unfold t
  ring

theorem windowTail (hb : 2 ≤ b) (k : ℕ) :
    ∃ N : ℕ, ∀ w ≥ N, ∀ (x M : ℕ) (z a : ℕ → ℂ) (J Y : ℂ), w ≤ x →
      (∀ i, x-w ≤ i → i < x → z i = 0) →
      (∀ i < x-w, ∃ d : ℤ, (M : ℂ)*z i = d) →
      HasSum (reciprocalTerm b a) Y →
      (∀ n ≤ w, z (x+n) = J*a n) →
      (∀ i : ℕ, ‖(M : ℂ)*(z (x+(i+(w+1)))-J*a (i+(w+1)))‖ ≤ (w:ℝ)^k*((i:ℝ)+1)^k) →
      1 ≤ (w:ℝ)^k * ‖(M : ℂ)*J*Y‖ → ‖(M : ℂ)*J*Y‖ ≤ (w:ℝ)^k →
      ¬ HasSum (reciprocalTerm b z) 0 := by
  obtain ⟨N,h⟩ := windowRoom hb k
  refine ⟨N+1,?_⟩
  intro w hw x M z a J Y wx left clear sum right growth low up
  obtain ⟨large,small⟩ := h w (by omega)
  let t := 1/(b:ℂ)
  have nz : t ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have lt : ‖t‖ < 1 := by
    simpa [t,map_div₀] using (reciprocalDisc hb).2
  let g (n : ℕ) := ((w:ℝ)^k*‖t‖^(w+1))*(((n-(w+1):ℕ):ℝ)+1)^k*‖t‖^(n-(w+1))
  have d := (tailSum nz lt k).mul_left ((w:ℝ)^k*‖t‖^(w+1))
  have l : (w:ℝ)^k*‖t‖^(w+1)*tailConstant t k < ‖(M:ℂ)*J*Y‖ :=
    lt_of_mul_lt_mul_left (small.trans_le low) (by positivity)
  refine windowNonzero hb wx left clear sum right (g:=g) (d.congr_fun ?_) ?_ l
    (by linarith)
  · intro i
    unfold g
    rw [Nat.add_sub_cancel]
    ring
  intro n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show w+1 ≤ n by omega)
  rw [add_comm (w+1) i,norm_div,norm_pow,Complex.norm_natCast,div_eq_mul_inv,← inv_pow]
  apply le_trans (mul_le_mul_of_nonneg_right (growth i) (by positivity))
  unfold g
  rw [Nat.add_sub_cancel,show ‖t‖ = (b:ℝ)⁻¹ by simp [t],pow_add]
  exact le_of_eq (by ring)
end ArticleI
