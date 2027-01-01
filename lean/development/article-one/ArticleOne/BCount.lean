import ArticleOne.BWeights
namespace I6B.Elim

theorem grow (R n l A : ℕ) (h : A*(R+n) ≤ l) :
    A^n * (l+R).choose R ≤ (l+(R+n)).choose (R+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih ((Nat.mul_le_mul_left A (Nat.le_succ (R+n))).trans h)
    rw [pow_succ',mul_assoc]
    apply (Nat.mul_le_mul_left A prev).trans
    rw [← Nat.add_assoc R n 1,← Nat.add_assoc l (R+n) 1]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < R+n+1 by omega)
    rw [Nat.choose_succ_right_eq,show l+(R+n)+1-(R+n) = l+1 by omega]
    calc
      _ = (l+(R+n)).choose (R+n) * (A*(R+n+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul ((Nat.choose_le_choose _ (Nat.le_succ _))) (by
        rw [← Nat.add_assoc] at h; omega)

def L (r k : ℕ) := r*(k-1)
def R (r k : ℕ) := k*(r-1)
def ell (r k d : ℕ) := 2*k*L r k^2*d^3

theorem margin (a r k d : ℕ) (hr : 0 < r) (hd : 0 < d) (hk : k = 2*(a+r)) :
    4 * (d^k * (k*ell r k d*d+1)^a * (ell r k d + R r k).choose (R r k)) ≤
      (ell r k d + L r k).choose (L r k) := by
  let l := ell r k d
  let W := 2*k*L r k*d
  have kp : 2 ≤ k := by omega
  have lp : 0 < L r k := Nat.mul_pos hr (by omega)
  have pl : 0 < l := by unfold l ell; positivity
  have eq : R r k + (2*a+r) = L r k := by
    unfold R L
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,mul_one,mul_one]
    have := Nat.mul_le_mul_left k (show 1 ≤ r from hr)
    have := Nat.mul_le_mul_left r (show 1 ≤ k by omega)
    simp only [mul_one] at *
    rw [mul_comm r k] at *
    omega
  have G := grow (R r k) (2*a+r) l (W*d^2) (by rw [eq]; unfold l ell W; exact le_of_eq (by ring))
  rw [eq] at G
  have H : 4 ≤ W := by
    have := Nat.le_mul_of_pos_right (2*k) lp
    exact le_trans (by omega) (Nat.le_mul_of_pos_right (2*k*L r k) hd)
  have H' := H.trans (Nat.le_self_pow (by omega : r ≠ 0) W)
  have P : k*l*d+1 ≤ W^2*d^2 := by
    have pos : 0 < k*l*d := by positivity
    calc
      _ ≤ 2*k*l*d := by nlinarith
      _ = _ := by unfold W l ell; ring
  rw [← mul_assoc]
  apply le_trans _ G
  apply Nat.mul_le_mul_right
  calc
    _ ≤ W^r * (d^k * (W^2*d^2)^a) :=
      Nat.mul_le_mul H' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left P _))
    _ = _ := by rw [hk]; ring

theorem count (a r k d H : ℕ) (hr : 0 < r) (hd : 0 < d) (hk : k = 2*(a+r)) :
    (2*H+1) * (d^k * (k*ell r k d*d+1)^a * (ell r k d + R r k).choose (R r k)) <
      (H+1) * (ell r k d + L r k).choose (L r k) := by
  have p := Nat.choose_pos (show R r k ≤ ell r k d + R r k from Nat.le_add_left _ _)
  have u := Nat.mul_le_mul_left (H+1) (margin a r k d hr hd hk)
  rw [← mul_assoc] at u
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) u
end I6B.Elim
