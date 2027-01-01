import Exact.Common
import Exact.Translate

/-! Section 8.1. The order estimate needed for the cutoff follows from
the unshifted order estimate, with the same list fixed before H. -/
noncomputable section
namespace ArticleI

theorem squareBelow {M : ℕ} (hm : 4 ≤ M) : M^2 ≤ 2^M := by
  induction M,hm using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n h]

theorem prefixRoom {m M H C d : ℕ} (e : m*M^3 ≤ C*H) (large : C*d < M) :
    m*d ≤ H := by
  have pos : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 3)
  calc
    m*d*M^3 = m*M^3*d := by ac_rfl
    _ ≤ C*H*d := Nat.mul_le_mul_right _ e
    _ = H*(C*d) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (large.le.trans (le_self_pow₀ pos (by decide)))

theorem truncatedOfOrder {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ord : OrderOfContact {p,q}) : TruncatedOrder {p,q} := by
  intro I _ f hf li hs a d
  obtain ⟨s,C,make⟩ := commonPrefix hp hq ne hs a
    (show ‖embed 0‖ < 1 by simp)
  obtain ⟨B,locate⟩ := ord I f hf li d
  refine ⟨3*B+2,C*d+4,by omega,?_⟩
  intro M H hm lo hi E range L l P nz offer
  obtain ⟨m,e,⟨r⟩⟩ := make M H (by omega) hi
  obtain ⟨Q,nq,deg,val⟩ := clearOffer f r.zero r.degree r.numerators r.equation range offer nz
  obtain ⟨j,hj,h⟩ := locate _ Q nq deg
  rw [val,PowerSeries.coeff_mul] at h
  obtain ⟨⟨b,w⟩,mem,t⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have le : b+w = j := Finset.mem_antidiagonal.mp mem
  refine ⟨w,?_,right_ne_zero_of_mul t⟩
  have u := prefixRoom (d:=d) e (by omega)
  have he : M^2 ≤ H := (squareBelow (by omega : 4 ≤ M)).trans lo
  have pos : 0 < H := lt_of_lt_of_le (by positivity) lo
  have v := Nat.mul_le_mul_left B (show H+m*d+1 ≤ 3*H by omega)
  nlinarith
end ArticleI
