import Core.Independent261
namespace II262
open II249 II258
variable {q n : ℕ}
theorem split (hq : 0 < q) (hn : 0 < n) :
    ∃ m, 0 < m ∧ Nat.Coprime m q ∧ n = m * part q n ∧ ∃ k : ℕ, part q n ∣ q^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have step (m a : ℕ) (hm : 0 < m) (cm : Nat.Coprime m q) (e : n = m*a)
        (d : ∃ k : ℕ, a ∣ q^k) : ∃ r, 0 < r ∧ Nat.Coprime r q ∧ n = r * part q n ∧ ∃ k : ℕ, part q n ∣ q^k := by
      have E : part q n = a := e.symm ▸ recover hq d hm cm
      exact (show ∃ r, 0 < r ∧ Nat.Coprime r q ∧ n = r * part q n ∧ ∃ k : ℕ, part q n ∣ q^k
        from ⟨m,hm,cm,by rw [E,e],by rwa [E]⟩)
    by_cases c : Nat.Coprime n q
    · exact step n 1 hn c (mul_one n).symm ⟨0,one_dvd _⟩
    let d := n.gcd q
    have dn : d ∣ n := Nat.gcd_dvd_left _ _
    have dq : d ∣ q := Nat.gcd_dvd_right _ _
    have hd : 1 < d := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left q hn) (Ne.symm c)
    obtain ⟨m,hm,cm,e,k,hk⟩ := ih (n/d) (Nat.div_lt_self hn hd)
      (Nat.div_pos (Nat.le_of_dvd hn dn) (by omega))
    apply step m (part q (n/d)*d) hm cm
    · rw [← mul_assoc,← e,Nat.div_mul_cancel dn]
    exact ⟨k+1,by rw [pow_succ]; exact Nat.mul_dvd_mul hk dq⟩

theorem cover (hq : 0 < q) (hn : 0 < n) :
    ∃ a m : ℕ, 0 < a ∧ (∃ k : ℕ, a ∣ q^k) ∧ 0 < m ∧ Nat.Coprime m q ∧
      n = m*a ∧ a = part q n ∧ (¬q ∣ n → ¬q ∣ a) := by
  obtain ⟨m,hm,c,e,d⟩ := split hq hn
  exact ⟨part q n,m,Nat.pos_of_ne_zero (fun z => hn.ne' (by rw [e,z,mul_zero])),d,hm,c,e,rfl,
    fun h dv => h (e.symm ▸ dvd_mul_of_dvd_right dv m)⟩

theorem sep (hq : 2 ≤ q) (a b : ℕ) (ha : ¬ Q q ∣ a) (hb : ¬ Q q ∣ b)
    (r : ℕ) (e : a = b * Q q^r) : a = b := by
  by_cases z : r = 0
  · simpa [z] using e
  exact False.elim (ha (e.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self _ z) b))
end II262
