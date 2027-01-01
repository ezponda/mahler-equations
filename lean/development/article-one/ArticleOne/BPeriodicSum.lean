import ArticleOne.BTruncate
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D T : ℕ} {z : ℂ}

def terms (u : ℕ → K) (z : ℂ) (n : ℕ) := embed (u n) * z^n

theorem dilate_sum {m : ℕ} (hm : 0 < m) (a : ℕ → K) {x : ℂ}
    (h : HasSum (terms a (z^m)) x) :
    HasSum (terms (liftSeq m a) z) x := by
  have inj : Function.Injective (fun n : ℕ => m*n) := fun _ _ e =>
    Nat.eq_of_mul_eq_mul_left hm e
  apply (inj.hasSum_iff ?_).mp
  · apply h.congr
    intro n
    simp [Function.comp,terms,liftSeq,Nat.mul_div_cancel_left _ hm,pow_mul]
  intro n hn
  have nd : ¬ m ∣ n := fun ⟨k,e⟩ => hn ⟨k,e.symm⟩
  simp [terms,liftSeq,nd]

theorem part_bound (a : Weight S M b D) (hs : Bases S) (p : 0 < T)
    {v : S → ℕ} (hv : v ∈ cube S T) (n : ℕ) :
    ‖embed (part a v n)‖ ≤ a.massBound*(T : ℝ)^D := by
  have pos : 0 ≤ a.massBound*(T : ℝ)^D :=
    (norm_nonneg _).trans (a.sample_bound (n := 1) p (fun _ => by simp [ν]))
  by_cases hn : n = 0
  · simpa [part,hn] using pos
  rw [part,ite_eq_right hn]
  by_cases h : primitive S n
  · have pn := Nat.pos_of_ne_zero hn
    rw [primitive_read a hs v pn h]
    apply a.sample_bound p
    intro i
    simpa [dil_shift hs _ pn,(primitive_iff hs pn).mp h] using (cube_small hv i).le
  simpa [primitiveWeight,h] using pos

theorem periodic_sum (pm : 0 < M) (u : ℕ → K) (hu : u 0 = 0) (p : HasPeriod M u)
    (hz : ‖z‖ < 1) {C : ℝ} (bd : ∀ n, ‖embed (u n)‖ ≤ C) :
    ∃ x : ℂ, HasSum (terms u z) x ∧ ‖x‖ ≤ (M*C)*‖(1-z^M)⁻¹‖ := by
  have su : Summable (terms u z) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left C)
    intro n
    rw [terms,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (bd n) (by positivity)
  let x := ∑' n, terms u z n
  refine ⟨x,su.hasSum,?_⟩
  have h : ∑' n, terms u z (n+1) = x := by
    have H := su.sum_add_tsum_nat_add 1
    simpa [terms,hu,x] using H
  have E : ∑' n, terms u z (n+(M+1)) = z^M*x := by
    rw [← h,← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [show n+(M+1) = n+1+M by omega,terms,p _ _ (by omega) (by omega) Nat.add_modEq_right,
      terms,pow_add]
    ring
  have Z := su.sum_add_tsum_nat_add (M+1)
  rw [E] at Z
  change _ + _ = x at Z
  have nz : 1-z^M ≠ 0 := by
    intro eq
    have lt := pow_lt_one₀ (norm_nonneg _) hz pm.ne'
    rw [← norm_pow,← sub_eq_zero.mp eq,norm_one] at lt
    exact lt.false
  have W : x = (∑ i ∈ Finset.range (M+1), terms u z i) * (1-z^M)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff nz]; linear_combination -Z
  conv => lhs; rw [W,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Finset.sum_range_succ',show terms u z 0 = 0 by simp [terms,hu],add_zero]
  apply (norm_sum_le _ _).trans
  have b (i : ℕ) : ‖terms u z i‖ ≤ C := by
    rw [terms,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)).trans (bd i)
  simpa using Finset.sum_le_sum (s := Finset.range M) (f := fun i => ‖terms u z (i+1)‖)
    (g := fun _ => C) (fun i _ => b _)
end I6B
