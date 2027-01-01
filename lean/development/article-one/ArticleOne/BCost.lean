import ArticleOne.BCount
noncomputable section
namespace I6B.Elim

def lengthCap (x : ℕ) := x*(2*x)
def degreeCap (x : ℕ) := 2*(2*x)*(lengthCap x)^2*x^3
def factorCap (x : ℕ) := 2*x*degreeCap x
def nextSize (x : ℕ) := x + lengthCap x + degreeCap x + factorCap x + factorCap x*x +
  (x+x*x+(x+2*x))
def singleExp (x : ℕ) := (x+x+x*x+(x+x+1))*x
def overhead (x : ℕ) := nextSize x + (x+nextSize x)+1

def price : ℕ → ℕ → ℕ
  | 0, x => singleExp x
  | n+1, x => singleExp x + overhead x + singleExp (nextSize x) + price n (nextSize x) + 1

theorem single_le (s x : ℕ) : singleExp x ≤ price s x := by
  cases s <;> simp only [price] <;> omega

theorem size_le (x : ℕ) : x ≤ nextSize x := by unfold nextSize; omega

theorem binary (x : ℕ) : x ≤ 2^x := Nat.lt_two_pow_self.le

theorem bin_mul {a b x y : ℕ} (p : a ≤ 2^x) (q : b ≤ 2^y) : a*b ≤ 2^(x+y) := by
  rw [pow_add]; exact Nat.mul_le_mul p q

theorem bin_succ {a x : ℕ} (p : a ≤ 2^x) : a+1 ≤ 2^(x+1) := by
  rw [pow_succ]
  have : 0 < 2^x := by positivity
  omega

theorem bin_pow {a b x y : ℕ} (p : a ≤ 2^x) (q : b ≤ y) : a^b ≤ 2^(x*y) := by
  rw [pow_mul]
  exact (Nat.pow_le_pow_left p b).trans (Nat.pow_le_pow_right (by positivity) q)

theorem sizes {x a r d k : ℕ} (hk : k = 2*(a+r)) (t : a+r ≤ x) (b : d ≤ x) :
    L r k ≤ nextSize x ∧ ell r k d ≤ nextSize x ∧ k*ell r k d ≤ nextSize x ∧
    k*ell r k d*d ≤ nextSize x := by
  have K : k ≤ 2*x := by omega
  have len : L r k ≤ lengthCap x := Nat.mul_le_mul (by omega) (by omega)
  have deg : ell r k d ≤ degreeCap x := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 K) (Nat.pow_le_pow_left len 2))
    (Nat.pow_le_pow_left b 3)
  have f : k*ell r k d ≤ factorCap x := Nat.mul_le_mul K deg
  have := Nat.mul_le_mul f b
  unfold nextSize
  omega

theorem next_mod {x M g B l k : ℕ} (gm : g ≤ x) (bm : B ≤ x) (km : k ≤ 2*x)
    (mm : M ≤ 2^x) (gl : g^l ≤ g*k) : M*g^(B+l) ≤ 2^nextSize x := by
  rw [pow_add,← mul_assoc]
  have hg := gm.trans (binary x)
  have E := bin_mul (bin_mul mm (bin_pow hg bm)) (gl.trans (bin_mul hg (km.trans (binary (2*x)))))
  exact E.trans (Nat.pow_le_pow_right (by decide) (by unfold nextSize; omega))

theorem next_height {x h d T f : ℕ} (dm : d ≤ x) (fm : f ≤ nextSize x)
    (tm : T ≤ 2^nextSize x) : f*(h+d*T)+1 ≤ (h+1)*2^overhead x := by
  have U := bin_mul (fm.trans (binary _)) (bin_succ (bin_mul (dm.trans (binary _)) tm))
  rw [show overhead x = nextSize x + (x+nextSize x+1) by unfold overhead; omega]
  have t := Nat.mul_le_mul_left (h+1) U
  have H := Nat.le_mul_of_pos_right (h+1) (show 0 < 2^(nextSize x+(x+nextSize x+1)) by positivity)
  by_cases z : f = 0
  · rw [z,zero_mul]; omega
  have U' := Nat.mul_le_mul_left f (show h+d*T+1 ≤ (h+1)*(d*T+1) by rw [Nat.add_mul,one_mul,Nat.mul_add,mul_one]; omega)
  rw [← mul_assoc,mul_comm (h+1),mul_assoc] at t
  exact le_trans (by rw [Nat.mul_add f (h+d*T) 1,mul_one] at U'; omega) t
end I6B.Elim
