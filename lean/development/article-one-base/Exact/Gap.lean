import Exact.Convergence

/-! A single polynomial majorant controls both tails in §8.1.
Only the gap immediately following the first nonzero term is used. -/
noncomputable section
namespace ArticleI

def tailConstant (z : ℂ) (k : ℕ) := ∑' i : ℕ, ((i:ℝ)+1)^k * ‖z‖^i

theorem tailSum {z : ℂ} (hz : z ≠ 0) (lt : ‖z‖ < 1) (k : ℕ) :
    HasSum (fun i : ℕ => ((i:ℝ)+1)^k * ‖z‖^i) (tailConstant z k) := by
  apply Summable.hasSum
  have t := summable_pow_mul_geometric_of_norm_lt_one k
    (by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using lt : ‖‖z‖‖ < 1)
  have s := ((summable_nat_add_iff 1).mpr t).div_const ‖z‖
  simpa only [Nat.cast_add,Nat.cast_one,pow_succ,← mul_assoc,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)] using s

theorem firstTerm {U : Series} {z : ℂ} {w G k : ℕ} {C : ℝ} (hz : z ≠ 0)
    (lt : ‖z‖ < 1) (hc : 0 ≤ C)
    (growth : ∀ i : ℕ, ‖component U i‖ ≤ C*((i:ℝ)+1)^k)
    (gap : ∀ i < w+G+1, i ≠ w → PowerSeries.coeff i U = 0)
    (val : HasSum (term U z) 0) :
    ‖component U w‖ ≤ C*((w:ℝ)+G+2)^k * ‖z‖^(G+1) * tailConstant z k := by
  let L := w+G+1
  have p : ∑ i ∈ Finset.range L, term U z i = term U z w := by
    apply Finset.sum_eq_single_of_mem w (Finset.mem_range.mpr (by unfold L;omega))
    intro i hi ne
    rw [term,gap i (Finset.mem_range.mp hi) ne,map_zero,zero_mul]
  have s := (hasSum_nat_add_iff' L).mpr val
  rw [p,zero_sub] at s
  have b := (tailSum hz lt k).mul_left (C*((L:ℝ)+1)^k*‖z‖^L)
  have bound : ‖-term U z w‖ ≤ C*((L:ℝ)+1)^k*‖z‖^L * tailConstant z k := by
    apply s.norm_le_of_bounded b
    intro i
    rw [term,norm_mul,norm_pow,pow_add]
    calc
      _ ≤ C*(((L:ℝ)+1)*((i:ℝ)+1))^k * (‖z‖^i*‖z‖^L) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply le_trans (growth _)
        apply mul_le_mul_of_nonneg_left _ hc
        apply pow_le_pow_left₀ (by positivity)
        rw [Nat.cast_add]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) i)]
      _ = _ := by rw [mul_pow];ring
  rw [norm_neg,term,norm_mul,norm_pow] at bound
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hz) w)
  apply le_trans bound
  rw [show (L:ℝ)+1 = (w:ℝ)+G+2 by unfold L;push_cast;ring,
    show L = w+(G+1) by unfold L;omega,pow_add]
  exact le_of_eq (by ring)

theorem conjugateBound {E : Type} (s : Finset E) (v : E → ℂ) {c : ℂ} {A Q : ℝ}
    (hq : 0 ≤ Q) (bound : ∀ i ∈ s, ‖v i‖ ≤ A)
    (prod : 1 ≤ ‖c‖*Q*∏ i ∈ s, ‖v i‖) :
    1 ≤ ‖c‖ * (Q*A^s.card) := by
  rw [← mul_assoc]
  apply le_trans prod
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) bound

theorem separatedNonzero {U : Series} {z : ℂ} {w G k : ℕ} {C D : ℝ} (hz : z ≠ 0)
    (lt : ‖z‖ < 1) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (growth : ∀ i : ℕ, ‖component U i‖ ≤ C*((i:ℝ)+1)^k)
    (gap : ∀ i < w+G+1, i ≠ w → PowerSeries.coeff i U = 0)
    (lower : 1 ≤ ‖component U w‖*D)
    (room : C*((w:ℝ)+G+2)^k * ‖z‖^(G+1) * tailConstant z k * D < 1) :
    ¬HasSum (term U z) 0 := by
  intro val
  exact (not_lt_of_ge (le_trans lower (mul_le_mul_of_nonneg_right
    (firstTerm hz lt hc growth gap val) hd))) room
end ArticleI
