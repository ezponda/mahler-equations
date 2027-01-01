import Exact.Pool

/-! A telescoping bound for collision counts. It only uses an upper
bound on the number of coefficient values of given cost. -/
noncomputable section
namespace ArticleI

theorem boxThreshold (t u k : ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, k*(d+u)^t ≤ (k+1)*d^t := by
  induction t generalizing k with
  | zero => exact ⟨0,fun d _ => by simp⟩
  | succ t ih =>
    obtain ⟨l,h⟩ := ih (2*k+1)
    refine ⟨l+2*k*u,?_⟩
    intro d hd
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k+1 by omega)
    rw [pow_succ,pow_succ]
    calc
      _ = ((2*k+1)*(d+u)^t)*(k*(d+u)) := by ring
      _ ≤ ((2*k+1+1)*d^t)*(k*(d+u)) :=
        Nat.mul_le_mul_right _ (h d (by omega))
      _ ≤ _ := by
        have v := Nat.mul_le_mul_left ((k+1)*d^t) (show 2*k*u ≤ d by omega)
        nlinarith only [v]

theorem slowStep (F : ℕ → ℕ) {k A : ℕ} (hk : 0 < k) (upper : F k ≤ A) :
    ∃ i < k, k*F (i+1) ≤ k*F i + A := by
  by_contra! h
  have large (j : ℕ) (hj : j ≤ k) : j*(A+1) ≤ k*F j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul]
      have := h j (by omega)
      have := ih (by omega)
      omega
  have := Nat.le_of_mul_le_mul_left (large k le_rfl) hk
  omega

theorem tooManyInputs {b H L e a r k C x y : ℕ}
    (hb : 0 < b) (ha : 0 < a) (hk : k = 128*b*(C+1)) (h : k ≤ H)
    (gain : H ≤ 32*b*(L*e)) (deficit : k*r ≤ (k+1)*a)
    (base : x ≤ C*H) (slow : k*y ≤ k*x + C*H) :
    (y+1)*r < L*e*a + x*a := by
  have kp : 0 < k := by rw [hk];positivity
  have hp := kp.trans_le h
  have r2 : r ≤ 2*a := Nat.le_of_mul_le_mul_left (le_trans deficit
    (by nlinarith [Nat.mul_le_mul_right a (show 1 ≤ k by omega)] : (k+1)*a ≤ k*(2*a))) kp
  have p := Nat.mul_le_mul_right x deficit
  have q := Nat.mul_le_mul_right r (show k*(y+1) ≤ k*x+(C+1)*H by nlinarith)
  have w := Nat.mul_le_mul_left ((C+1)*H) r2
  have v := Nat.mul_le_mul_right a base
  have g : 4*(C+1)*H*a ≤ k*(L*e*a) := by
    rw [hk]
    nlinarith only [Nat.mul_le_mul_left (4*(C+1)*a) gain]
  have z : 0 < (C+2)*H*a := by positivity
  suffices k*((y+1)*r) < k*(L*e*a+x*a) from Nat.lt_of_mul_lt_mul_left this
  nlinarith only [p,q,w,v,g,z]

theorem bitGain {M H b e : ℕ} (hb : 0 < b) (hm : b ≤ M)
    (den : H+1 ≤ 16*M^2*e) : H ≤ 32*b*((M^2/b)*e) := by
  have v := Nat.mod_add_div (M^2) b
  have m := Nat.mod_lt (M^2) hb
  have z : 1 ≤ M^2/b := (Nat.le_div_iff_mul_le hb).mpr (by nlinarith)
  have r := Nat.mul_le_mul_left b z
  have t : M^2 ≤ 2*b*(M^2/b) := by nlinarith
  nlinarith only [Nat.mul_le_mul_right e t,den]

instance poolFinite (s : Constants) (n : ℕ) : Finite (Pool s n) := by
  obtain ⟨_,u⟩ := poolCodes s
  obtain ⟨i⟩ := u n
  exact Finite.of_injective i i.injective

noncomputable instance poolFintype (s : Constants) (n : ℕ) : Fintype (Pool s n) :=
  Fintype.ofFinite _

def bits (s : Constants) (n : ℕ) := Nat.log 2 (Fintype.card (Pool s n))

theorem bitLow (s : Constants) (n : ℕ) : 2^bits s n ≤ Fintype.card (Pool s n) := by
  have : Nonempty (Pool s n) := ⟨⟨0,.zero n⟩⟩
  exact Nat.pow_log_le_self _ Fintype.card_pos.ne'

theorem bitHigh (s : Constants) (n : ℕ) : Fintype.card (Pool s n) < 2^(bits s n+1) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem bitCap (s : Constants) : ∃ C : ℕ, ∀ n : ℕ, bits s n ≤ C*(n+1) := by
  obtain ⟨C,c⟩ := poolCodes s
  refine ⟨C,?_⟩
  intro n
  obtain ⟨v⟩ := c n
  have e := (bitLow s n).trans (Fintype.card_le_of_injective v v.injective)
  rw [Fintype.card_fin] at e
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
end ArticleI
