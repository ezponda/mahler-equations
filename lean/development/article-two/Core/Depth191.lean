import Core.Density190
import Mathlib.Data.Nat.Factorization.Basic
noncomputable section
namespace II191
open Finset
open scoped Classical

theorem gap {p q n n' j h s : ℕ} (hp : p.Prime) (hq : 0 < q) (pd : p ∣ q)
    (hn : 0 < n) (hn' : 0 < n') (co : n.Coprime q) (co' : n'.Coprime q)
    (bound : (q^h*n').factorization p ≤ (q^j*n).factorization p + s*q.factorization p) :
    h ≤ j+s := by
  have E (i b : ℕ) (hb : 0 < b) (c : b.Coprime q) :
      (q^i*b).factorization p = i*q.factorization p := by
    have nd : ¬ p ∣ b := fun d => hp.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd d pd)
    rw [Nat.factorization_mul (pow_pos hq i).ne' hb.ne',Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd nd,
      add_zero]
  rw [E h n' hn' co',E j n hn co,← add_mul] at bound
  exact le_of_mul_le_mul_right bound (hp.factorization_pos_of_dvd hq.ne' pd)

theorem delay {l r : ℕ → ℝ} {a b L U C : ℝ} {s k h : ℕ}
    (la : 1 ≤ a) (ab : a ≤ b) (lpos : 0 < L) (u : U ≤ C*L)
    (lr : ∀ i ≤ h, l i ≤ r i)
    (left : ∀ i < h, l i ≥ L ∨ l (i+1) = l i * a)
    (right : ∀ i < h, r i ≤ U ∨ r (i+1) = r i * b)
    (endL : L ≤ l h) (endR : r h ≤ U)
    (surv : ∀ i < h, i+s < h → r (i+1) = r i * b)
    (cap : ∀ i : ℕ, (b/a)^i ≤ C*a^s → i ≤ k) :
    h+1 ≤ 1+s+k := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := pa.trans_le ab
  have back (i : ℕ) (hi : i ≤ h) : L ≤ l i * a^(h-i) ∧ r i ≤ U := by
    induction hi using Nat.decreasingInduction with
    | self => simpa using And.intro endL endR
    | of_succ i hi ih =>
      constructor
      · rcases left i hi with H|H
        · exact H.trans (le_mul_of_one_le_right (lpos.le.trans H) (one_le_pow₀ la))
        · rw [show h-i = h-(i+1)+1 by omega,pow_succ',← mul_assoc,← H]
          exact ih.1
      · rcases right i hi with H|H
        · exact H
        · have pos := pos_of_mul_pos_left (lpos.trans_le ih.1) (pow_nonneg pa.le _)
          have ri := pos.trans_le (lr _ hi)
          rw [H] at ri
          exact (le_mul_of_one_le_right (pos_of_mul_pos_left ri pb.le).le (la.trans ab)).trans
            (H ▸ ih.2)
  let j := h-s
  have jh : j ≤ h := Nat.sub_le _ _
  have grow (i : ℕ) (hi : i ≤ j) : r i = r 0*b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [surv i (by omega) (by unfold j at hi; omega),ih (by omega),pow_succ,mul_assoc]
  have low := (back 0 (Nat.zero_le h)).1
  rw [Nat.sub_zero] at low
  have lp := pos_of_mul_pos_left (lpos.trans_le low) (pow_nonneg pa.le _)
  have L0 : L ≤ r 0 * a^(j+s) := low.trans
    (mul_le_mul (lr _ (Nat.zero_le h)) (pow_le_pow_right₀ la (by unfold j; omega))
      (pow_nonneg pa.le _) (lp.le.trans (lr _ (Nat.zero_le h))))
  have high := (back j jh).2.trans u
  rw [grow j le_rfl] at high
  have jk : j ≤ k := by
    apply cap
    rw [div_pow,div_le_iff₀ (pow_pos pa _)]
    apply le_of_mul_le_mul_right _ lpos
    calc
      b^j * L ≤ b^j * (r 0*a^(j+s)) := by gcongr
      _ = r 0*b^j * a^(j+s) := by ring
      _ ≤ C*L * a^(j+s) := by gcongr
      _ = C*a^s*a^j*L := by rw [pow_add]; ring
  unfold j at jk
  omega
end II191
