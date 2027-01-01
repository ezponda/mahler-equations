import Core.Pull247
noncomputable section
namespace II247
open II246 II176 Finset
variable {k : Type} [Field k] (f : kˣ →* ℂ) {m n q r : ℕ}
def psi (d : kˣ →₀ ℚ) (i : ℕ) := hat f d i / i
theorem bound (unit : ∀ x, ‖f x‖ = 1) (d : kˣ →₀ ℚ) :
    ∃ B : ℝ, ∀ i, ‖hat f d i‖ ≤ B := by
  refine ⟨∑ x ∈ d.support, ‖(d x : ℂ)‖,fun i => ?_⟩
  unfold hat Finsupp.sum
  exact (norm_sum_le _ _).trans (by simp [norm_mul,norm_pow,unit])
theorem tel (inj : Function.Injective f) (hq : 2 ≤ q)
    (card : Nat.card (rootsOfUnity q k) = q) [IsAlgClosed k]
    (hr : ¬ q ∣ r) (d : kˣ →₀ ℚ) (N : ℕ) :
    (∑ j ∈ range (N+1), psi f (pull q d - d) (q^j*r)) = -psi f d (q^N*r) := by
  induction N with
  | zero => simp [psi,sub,cancel f inj (by omega : 0 < q) card d hr,neg_div]
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ',mul_assoc,psi,psi,psi,sub,image f (by omega) card]
    push_cast
    have nq : (q:ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have nr : (r:ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 from fun z => hr (z ▸ dvd_zero q))
    field_simp
    <;> ring
theorem forced (unit : ∀ x, ‖f x‖ = 1) (hq : 2 ≤ q) (hr : 0 < r)
    (d : kˣ →₀ ℚ) (z : ℂ) (N : ℕ) (h : ∀ j ≥ N, z = -psi f d (q^j*r)) : z = 0 := by
  by_contra hn
  obtain ⟨B,hB⟩ := bound f unit d
  obtain ⟨i,hi⟩ := exists_nat_gt (B / ‖z‖)
  let j := N+i
  have E := congrArg norm (h j (Nat.le_add_right _ _))
  rw [norm_neg,psi,norm_div,Complex.norm_natCast] at E
  have p := Nat.mul_pos (pow_pos (by omega : 0 < q) j) hr
  have e := (eq_div_iff (by exact_mod_cast p.ne' : ((q^j*r:ℕ):ℝ) ≠ 0)).mp E
  have le : i ≤ q^j*r := by
    exact (Nat.le_add_left _ _).trans ((show j < 2^j from Nat.lt_two_pow_self).le.trans
      ((Nat.pow_le_pow_left hq j).trans (Nat.le_mul_of_pos_right _ hr)))
  have gt := (div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hi
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (norm_nonneg z)).trans
    (e.le.trans (hB _)))) (by rwa [mul_comm])
end II247
