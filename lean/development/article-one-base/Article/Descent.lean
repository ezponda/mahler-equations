import Std
/-! Sections 7.3 and 7.4. The same integer weight controls the fast
monomial descent and the length of private division branches. -/
namespace Article.Descent

def digits (b : Nat) : List Nat → Nat
  | [] => 0
  | a::xs => a * b^xs.length + digits b xs

def weight (d : Nat) (xs : List Nat) :=
  xs.sum * (d+2)^xs.length + digits (d+2) xs

def Earlier (xs ys : List Nat) :=
  xs.sum < ys.sum ∨ (xs.sum = ys.sum ∧ List.Lex (· < ·) xs ys)

theorem smallDigits {xs : List Nat} {b : Nat} (h : xs.sum < b) :
    digits b xs < b^xs.length := by
  induction xs with
  | nil => simp [digits]
  | cons a xs ih =>
    rw [List.sum_cons] at h
    rw [digits,List.length_cons,Nat.pow_succ,Nat.mul_comm (b^xs.length)]
    have step := Nat.mul_le_mul_right (b^xs.length) (show a+1 ≤ b by omega)
    rw [Nat.succ_mul] at step
    have := ih (by omega)
    omega

theorem lexDigits {xs ys : List Nat} {b : Nat} (h : List.Lex (· < ·) xs ys)
    (len : xs.length = ys.length) (hx : xs.sum < b) :
    digits b xs < digits b ys := by
  induction h with
  | nil => simp at len
  | @rel a xs c ys hac =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    rw [List.sum_cons] at hx
    have small := smallDigits (xs := xs) (b := b) (by omega)
    have step := Nat.mul_le_mul_right (b^xs.length) hac
    rw [Nat.succ_mul] at step
    rw [digits,digits,← len]
    omega
  | cons h ih =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    rw [List.sum_cons] at hx
    rw [digits,digits,len]
    exact Nat.add_lt_add_left (ih len (by omega)) _

theorem weightDrops {xs ys : List Nat} {d : Nat} (h : Earlier xs ys)
    (len : xs.length = ys.length) (hy : ys.sum ≤ d) :
    weight d xs < weight d ys := by
  unfold weight
  rw [← len]
  rcases h with lt|⟨eq,lex⟩
  · have step := Nat.mul_le_mul_right ((d+2)^xs.length) lt
    rw [Nat.succ_mul] at step
    have := smallDigits (xs := xs) (b := d+2) (by omega)
    omega
  · rw [eq]
    exact Nat.add_lt_add_left (lexDigits lex len (by omega)) _

theorem weightBound {xs : List Nat} {d : Nat} (h : xs.sum ≤ d) :
    weight d xs < (d+2)^(xs.length+1) := by
  unfold weight
  rw [Nat.pow_succ,Nat.mul_comm ((d+2)^xs.length)]
  have step := Nat.mul_le_mul_right ((d+2)^xs.length) (show xs.sum+1 ≤ d+2 by omega)
  rw [Nat.succ_mul] at step
  have := smallDigits (xs := xs) (b := d+2) (by omega)
  omega

/-- The state type should consist of nonzero polynomials. Vanish p w
means that all coefficients below w vanish after evaluation, including
the possibility of identically zero evaluation. No finite order assumed. -/
structure Stage (P : Type) where
  lead : P → List Nat
  degree : P → Nat
  height : P → Nat
  vanish : P → Nat → Prop

variable {P : Type} (s : Stage P)

def Step (D C : Nat) : Prop :=
  ∀ p : P, s.degree p ≤ D → 0 < (s.lead p).sum →
    ∃ q : P, (s.lead q).length = (s.lead p).length ∧ Earlier (s.lead q) (s.lead p) ∧
      s.degree q ≤ 2 * s.degree p ∧ s.height q + 1 ≤ C * (s.height p + 1) ∧
      ∀ w, s.vanish p w → s.vanish q w

theorem eliminate {C D d N : Nat} (hc : 0 < C) (step : Step s D C)
    (p : P) (hd : (s.lead p).sum ≤ d) (fuel : weight d (s.lead p) ≤ N)
    (room : 2^N * s.degree p ≤ D) :
    ∃ q : P, (s.lead q).sum = 0 ∧ s.degree q ≤ D ∧
      s.height q + 1 ≤ C^N * (s.height p + 1) ∧
      ∀ w, s.vanish p w → s.vanish q w := by
  induction N generalizing p with
  | zero =>
    have h := Nat.mul_le_mul_left (s.lead p).sum
      (Nat.pow_pos (a := d+2) (n := (s.lead p).length) (by omega))
    rw [Nat.mul_one] at h
    unfold weight at fuel
    exact ⟨p,by omega,by simpa using room,by simp,fun _ e => e⟩
  | succ N ih =>
    have cur : s.degree p ≤ D := by
      have h := Nat.mul_le_mul_right (s.degree p) (Nat.pow_pos (a := 2) (n := N+1) (by decide))
      rw [Nat.one_mul] at h
      omega
    by_cases hz : (s.lead p).sum = 0
    · refine ⟨p,hz,cur,?_,fun _ e => e⟩
      simpa using Nat.mul_le_mul_right (s.height p + 1) (Nat.pow_pos (n := N+1) hc)
    obtain ⟨q,len,lt,dq,hq,vq⟩ := step p cur (by omega)
    have drop := weightDrops lt len hd
    have ds : (s.lead q).sum ≤ d := by unfold Earlier at lt; omega
    rw [Nat.pow_succ,Nat.mul_assoc] at room
    obtain ⟨r,z,dr,hr,vr⟩ := ih q ds (by omega)
      (Nat.le_trans (Nat.mul_le_mul_left _ dq) room)
    refine ⟨r,z,dr,?_,fun w h => vr w (vq w h)⟩
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans hr (Nat.mul_le_mul_left _ hq)

/-- One slope, with all constants chosen before the input height.
The terminal estimate is needed only on the slow variables. -/
theorem oneSlope
    (steps : ∀ D, ∃ C, 0 < C ∧ Step s D C)
    (terminal : ∀ D, ∃ A, ∀ q, s.degree q ≤ D → (s.lead q).sum = 0 →
      ∀ w, s.vanish q w → w ≤ A * (s.height q + 1))
    (d m : Nat) :
    ∃ K, ∀ p, (s.lead p).length = m → (s.lead p).sum ≤ d → s.degree p ≤ d →
      ∀ H, s.height p ≤ H → ∀ w, s.vanish p w → w ≤ K * (H + 1) := by
  let N := (d+2)^(m+1)
  let D := 2^N * d
  obtain ⟨C,hc,step⟩ := steps D
  obtain ⟨A,finish⟩ := terminal D
  refine ⟨A * C^N,?_⟩
  intro p len hd deg H hp w hw
  have fuel := weightBound hd
  rw [len] at fuel
  obtain ⟨q,z,dq,hq,vq⟩ := eliminate s hc step p hd (Nat.le_of_lt fuel)
    (Nat.mul_le_mul_left _ deg)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (finish q dq z w (vq w hw)) (Nat.mul_le_mul_left A
    (Nat.le_trans hq (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp 1))))
end Article.Descent
