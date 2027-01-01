import Core.Path250
noncomputable section
namespace II250
open Finset
theorem rectangle (a N : ℕ) (f : ℕ → ℚ) :
    ∑ r ∈ range a, ∑ j ∈ range N, f (j*a+r) = ∑ i ∈ range (N*a), f i := by
  induction N with
  | zero => simp
  | succ N ih => simp only [sum_range_succ,sum_add_distrib,ih,Nat.succ_mul,sum_range_add]
theorem count (a N v : ℕ) (hv : v ≤ N*a) (B : ℚ) :
    (∑ r ∈ range a, ∑ j ∈ range N, if N*a ≤ j*a+r+v then B else 0) = v*B := by
  rw [rectangle a N (fun i => if N*a ≤ i+v then B else 0)]
  have E : (range (N*a)).filter (fun i => N*a ≤ i+v) = Ico (N*a-v) (N*a) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter,E,sum_const,Nat.card_Ico,Nat.sub_sub_self hv,nsmul_eq_mul]
variable {C : Type} [Field C] {p q N : ℕ}
theorem hit (hp : p.Prime) (hq : 0 < q) (z : Cˣ)
    (hz : orderOf z = p^N) (r j m : ℕ) (hm : 0 < m) :
    (z^(p^r*q^j))^m = 1 ↔ N ≤ j*q.factorization p+r+m.factorization p := by
  have pp := hp.pos
  rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one,hz,hp.pow_dvd_iff_le_factorization (by positivity),
    Nat.factorization_mul (by positivity) hm.ne',Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self hp,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,add_comm r]
end II250
