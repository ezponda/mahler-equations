import Mixed.Definitions
namespace Mixed

private theorem eq_of_prime_dvd {p r : Nat} (hp : PrimeFactor p)
    (hr : PrimeFactor r) (hd : r ∣ p) : r = p := by
  obtain ⟨k, hk⟩ := hd
  have pp := hp.1
  have rp := hr.1
  rcases hp.2 r k (show p ∣ r * k from ⟨1, by rw [Nat.mul_one, ← hk]⟩) with h | h
  · exact Nat.dvd_antisymm ⟨k, hk⟩ h
  · have hk' : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e, Nat.mul_zero] at hk
      omega
    have := Nat.le_of_dvd hk' h
    have big := Nat.mul_lt_mul_of_pos_right (show 1 < r by omega) hk'
    rw [Nat.one_mul] at big
    omega

private theorem smooth_mul (I : Nat → Prop) {p : Nat} (hp : PrimeFactor p)
    (hi : I p) (d : Nat) : Smooth I (p*d) ↔ Smooth I d := by
  constructor
  · intro h r hr hd
    exact h r hr (Nat.dvd_mul_left_of_dvd hd p)
  · intro h r hr hd
    rcases hr.2 p d hd with h1 | h2
    · exact (eq_of_prime_dvd hp hr h1).symm ▸ hi
    · exact h r hr h2

private theorem smooth_drop (I : Nat → Prop) {p : Nat} (hp : PrimeFactor p)
    (d : Nat) : Smooth (dropPrime I p) d ↔ Smooth I d ∧ ¬ p ∣ d := by
  constructor
  · intro h
    exact ⟨fun r hr hd => (h r hr hd).1, fun hd => (h p hp hd).2 rfl⟩
  · intro h r hr hd
    exact ⟨h.1 r hr hd, fun e => h.2 (e ▸ hd)⟩

private theorem hit_congr {I J : Nat → Prop} {n d m k : Nat}
    (h : (d ∣ n ∧ Smooth I d) ↔ (k ∣ m ∧ Smooth J k)) :
    hit I n d = hit J m k := by
  unfold hit
  split <;> split <;> simp_all

theorem tally_remove (I : Nat → Prop) {p : Nat} (hp : PrimeFactor p)
    (hi : I p) (n k : Nat) :
    tally I n k = tally (dropPrime I p) n k +
        (if p ∣ n then tally I (n/p) (k/p) else 0) := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [tally, tally, ih, Nat.succ_div]
    by_cases hd : p ∣ k+1
    · rw [if_pos hd]
      have hzero : hit (dropPrime I p) n (k+1) = 0 := by
        simp [hit, smooth_drop I hp, hd]
      rw [hzero, Nat.add_zero]
      by_cases hn : p ∣ n
      · rw [if_pos hn, if_pos hn, tally, Nat.add_assoc]
        have eq : k+1 = p*(k/p+1) := by
          have h := Nat.mul_div_cancel' hd
          rw [Nat.succ_div, if_pos hd] at h
          exact h.symm
        have hdiv : k+1 ∣ n ↔ k/p+1 ∣ n/p := by
          calc
            k+1 ∣ n ↔ p*(k/p+1) ∣ p*(n/p) := by rw [Nat.mul_div_cancel' hn, ← eq]
            _ ↔ _ := Nat.mul_dvd_mul_iff_left (by have := hp.1; omega)
        have hsm : Smooth I (k+1) ↔ Smooth I (k/p+1) := by
          rw [eq, smooth_mul I hp hi]
        rw [hit_congr (and_congr hdiv hsm)]
        omega
      · have hnot : ¬ k+1 ∣ n := fun h => hn (Nat.dvd_trans hd h)
        simp [hn, hit, hnot]
    · have eq : hit I n (k+1) = hit (dropPrime I p) n (k+1) := by
        apply hit_congr
        simp [smooth_drop I hp, hd]
      simp only [eq, if_neg hd, Nat.add_zero]
      omega

end Mixed
