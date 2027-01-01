import ArticleOne.BAuxiliary
namespace I6B

theorem choose_loss (d k u : ℕ) (le : u ≤ d) :
    d*((d+k).choose k - (d-u+k).choose k) ≤ u*k*(d+k).choose k := by
  cases k with
  | zero => simp
  | succ k =>
    have E : (d+k.succ).choose k.succ ≤ (d-u+k.succ).choose k.succ + u*(d+k).choose k := by
      induction u with
      | zero => simp
      | succ u ih =>
        have H := ih (by omega)
        rw [show d-u+k.succ = (d-(u+1)+k.succ)+1 by omega,Nat.choose_succ_succ] at H
        have h := Nat.choose_le_choose k (show d-(u+1)+k.succ ≤ d+k by omega)
        rw [Nat.succ_mul]
        omega
    calc
      _ ≤ d*(u*(d+k).choose k) := Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr (by rw [add_comm (u*_)]; exact E))
      _ = u*((d+k).choose k*d) := by ring
      _ ≤ u*((d+k).choose k*(d+k+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [mul_comm _ (d+k+1),Nat.add_one_mul_choose_eq,← Nat.add_assoc d k 1]; ring

theorem local_cost (d k u A e F H m R : ℕ) (pd : 0 < d) (le : u ≤ d)
    (wide : 2*F*e*A*u*k ≤ d) (err : 2*F*e*R*m ≤ H) :
    F*(e*(A*(H/m)+R)*(m*(d+k).choose k)) ≤
      H*(d+k).choose k + F*(A*(H/m)*(e*(m*(d-u+k).choose k))) := by
  let X := (d+k).choose k
  let Y := (d-u+k).choose k
  have loss : 2*F*e*A*(X-Y) ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ pd
    calc
      _ = 2*F*e*A*(d*(X-Y)) := by ring
      _ ≤ 2*F*e*A*(u*k*X) := Nat.mul_le_mul_left _ (choose_loss d k u le)
      _ = 2*F*e*A*u*k*X := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ wide
  have h := Nat.mul_le_mul loss (Nat.div_mul_le_self H m)
  have h' := Nat.mul_le_mul_right X err
  rw [Nat.mul_sub, Nat.sub_mul] at h
  change F*(e*(A*(H/m)+R)*(m*X)) ≤ H*X + F*(A*(H/m)*(e*(m*Y)))
  have hh := Nat.le_add_of_sub_le h
  nlinarith only [hh,h']

theorem strict_count {T : Type} [Fintype T] (d k u A e F H B : ℕ) (m R : T → ℕ)
    (pd : 0 < d) (le : u ≤ d) (wide : 2*F*e*A*u*k ≤ d)
    (err : ∀ t, 2*F*e*R t*m t ≤ H) (pay : Fintype.card T < F*B) :
    (∏ t, (2^(e*(A*(H/m t)+R t)))^(m t*(d+k).choose k)) <
      (2^B)^((H+1)*(d+k).choose k) *
        ∏ t, (2^(A*(H/m t)))^(e*(m t*(d-u+k).choose k)) := by
  simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  apply lt_of_mul_lt_mul_left' (a := F)
  rw [Nat.mul_add,Finset.mul_sum,Finset.mul_sum]
  have cost := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => local_cost d k u A e F H (m t) (R t) pd le wide (err t))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at cost
  apply cost.trans_lt
  apply Nat.add_lt_add_right
  have pos := Nat.choose_pos (show k ≤ d+k by omega)
  calc
    _ ≤ Fintype.card T * ((H+1)*(d+k).choose k) := by gcongr; omega
    _ < F*B*((H+1)*(d+k).choose k) := Nat.mul_lt_mul_of_pos_right pay (by positivity)
    _ = _ := by ring
end I6B
