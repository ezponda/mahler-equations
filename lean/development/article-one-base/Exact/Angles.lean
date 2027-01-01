import Exact.FailureCover

/-! Discretization by powers of M. The diagonal level is rounded up
to a power of q before the individual abscissae are considered. -/
noncomputable section
namespace ArticleI

theorem roundedPower {a t r : ℕ} (ha : 0 < a) (le : a ≤ t) (hr : 1 < r) :
    ∃ i : ℕ, t ≤ a*r^i ∧ a*r^i < t*r := by
  have ex : ∃ i : ℕ, t ≤ a*r^i := ⟨t, (Nat.lt_two_pow_self (n:=t)).le.trans
    ((Nat.pow_le_pow_left hr _).trans (Nat.le_mul_of_pos_left _ ha))⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  have ht := ha.trans_le le
  generalize e : Nat.find ex = i
  cases i with
  | zero =>
    rw [pow_zero,mul_one]
    exact le.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left hr ht)
  | succ i =>
    have u := Nat.find_min ex (show i < Nat.find ex by omega)
    rw [pow_succ,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_not_ge u) (by omega)

structure Trial where
  P : ℕ
  Q : ℕ
  A : ℤ
  C : ℤ
  bezout : A * Q = C * P + 1

def RegularAngle (M : ℕ) (r : Trial) :=
  ∀ h : ℤ, h ≠ 0 → h.natAbs ≤ M^3 → ∀ k : ℤ,
    r.P*r.Q < M^40*(h*(r.A*r.Q)-k*((r.P*r.Q:ℕ):ℤ)).natAbs

def OnBand (p q M L x : ℕ) (r : Trial) :=
  (∃ i : ℕ, r.P = p^i) ∧ (∃ j : ℕ, r.Q = q^j) ∧
  M^x ≤ r.P ∧ r.P < p*M^x ∧ L ≤ r.P*r.Q ∧ r.P*r.Q ≤ q*L

variable {p q M B L x y : ℕ}

theorem trialExists (hp : 1 < p) (hq : 1 < q) (cop : p.Coprime q)
    (hm : 2 ≤ M) (hb : 0 < B) (lo : p*B*M^(x+y) ≤ L) :
    ∃ r, OnBand p q M L x r ∧ B*M^y ≤ r.Q := by
  obtain ⟨i,u,v⟩ := roundedPower (a:=1) (t:=M^x) Nat.one_pos
    (by exact pow_pos (show 0 < M by omega) _) hp
  rw [one_mul] at u v
  rw [mul_comm _ p] at v
  have le : p^i*(B*M^y) ≤ L := by
    apply (Nat.mul_le_mul_right _ v.le).trans
    rw [show p*M^x*(B*M^y) = p*B*M^(x+y) by rw [pow_add];ring]
    exact lo
  have bound : p^i ≤ L := (Nat.le_mul_of_pos_right _ (by positivity : 0 < B*M^y)).trans le
  obtain ⟨j,l,g⟩ := roundedPower (by positivity : 0 < p^i) bound hq
  obtain ⟨A,C,e⟩ := (cop.symm.pow j i).isCoprime
  have bez : A*((q^j:ℕ):ℤ) = -C*((p^i:ℕ):ℤ)+1 := by rw [neg_mul,← e];ring
  refine ⟨⟨p^i,q^j,A,-C,bez⟩,⟨⟨i,rfl⟩,⟨j,rfl⟩,u,v,l,?_⟩,?_⟩
  · rw [mul_comm q L]
    exact g.le
  · exact Nat.le_of_mul_le_mul_left (le.trans l) (by positivity)

theorem productCeiling (hp : p ≤ M) (hq : q ≤ M) {r : Trial}
    (b : OnBand p q M L x r) (hi : L ≤ p*B*M^(x+y)*q) :
    r.P*r.Q ≤ B*M^(x+y)*M^3 := by
  have u := b.2.2.2.2.2.trans (Nat.mul_le_mul_left _ hi)
  apply u.trans
  rw [show q*(p*B*M^(x+y)*q) = B*M^(x+y)*(p*q*q) by ring]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul (Nat.mul_le_mul hp hq) hq).trans_eq (by ring))

theorem failedTrial (hm : 2 ≤ M) (hb : M^36 ≤ B)
    (hx : 8 ≤ x) {r : Trial} (b : OnBand p q M L x r)
    (qy : B*M^y ≤ r.Q) (size : r.P*r.Q ≤ B*M^(x+y)*M^3)
    (bad : ¬ RegularAngle M r) :
    ∃ c : ℚ, Nonempty (Obstruction p q M B x y (x+y) 3 36 c) := by
  have m : 0 < M := by omega
  have bp : 0 < B := lt_of_lt_of_le (pow_pos m _) hb
  have qp : 0 < r.Q := (Nat.mul_pos bp (pow_pos m _)).trans_le qy
  unfold RegularAngle at bad
  push Not at bad
  obtain ⟨h,hn,hbnd,k,e⟩ := bad
  let d := h*r.A-k*r.P
  let a := h-d*r.Q
  have small : M^40*(d*r.Q).natAbs ≤ r.P*r.Q := by
    rw [show d*(r.Q:ℤ) = h*(r.A*r.Q)-k*((r.P*r.Q:ℕ):ℤ) by unfold d;push_cast;ring]
    exact e
  have dp : (r.P:ℤ) ∣ a := by
    refine ⟨k*r.Q-h*r.C,?_⟩
    unfold a d
    rw [sub_mul,mul_assoc h,r.bezout]
    ring
  obtain ⟨⟨i,ei⟩,⟨j,ej⟩,px,_⟩ := b
  have big := (Nat.pow_lt_pow_right (a:=M) hm (by omega : 3 < x)).trans_le px
  have ne : a ≠ h := by
    intro g
    rw [g] at dp
    exact (not_le_of_gt big) ((Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
      (Int.natCast_dvd.mp dp)).trans hbnd)
  refine ⟨(a:ℚ)/h,⟨⟨a,h,⟨hn,rfl⟩,ne,hbnd,?_,⟨i,by rw [← ei];exact ⟨px,dp⟩⟩,
    ⟨j,?_⟩⟩⟩⟩
  · let T := B*M^(x+y)
    have den : h.natAbs*M^36*M ≤ T := by
      have low := Nat.mul_le_mul hb (Nat.pow_le_pow_right m (by omega : 4 ≤ x+y))
      exact (Nat.mul_le_mul_right M (Nat.mul_le_mul_right _ hbnd)).trans (by
        rw [show M^3*M^36*M = M^36*M^4 by ring];exact low)
    have num : (d*r.Q).natAbs*M^36*M ≤ T := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos m 3)
      rw [show (d*r.Q).natAbs*M^36*M*M^3 = M^40*(d*r.Q).natAbs by ring]
      exact small.trans size
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
    apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Int.natAbs_sub_le h (d*r.Q))) hm).trans
    rw [add_mul,add_mul,mul_two]
    exact Nat.add_le_add den num
  · rw [← ej]
    refine ⟨qy,?_⟩
    rw [show a-h = -d*r.Q by unfold a;ring]
    exact dvd_mul_left _ _
end ArticleI
