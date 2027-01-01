import Mixed.Definitions
namespace Mixed

theorem splitLevels (p : Nat) (l : List Nat) :
    ∃ c : Nat, ∃ t : List Nat, mass p l = c + p * mass p t ∧
      l.length = c + t.length ∧ (0 ∈ l → 0 < c) := by
  induction l with
  | nil => exact ⟨0, [], by simp [mass]⟩
  | cons a l ih =>
    obtain ⟨c, t, he, hl, hz⟩ := ih
    cases a with
    | zero =>
      refine ⟨c+1, t, ?_, by simp [hl]; omega, by omega⟩
      simp only [mass, List.map_cons, List.sum_cons, Nat.pow_zero] at *
      omega
    | succ a =>
      refine ⟨c, a::t, ?_, by simp [hl, Nat.add_assoc], by simpa using hz⟩
      simp only [mass, List.map_cons, List.sum_cons, Nat.pow_succ, Nat.mul_add] at *
      rw [Nat.mul_comm (p^a) p]
      omega

theorem carryMass (p : Nat) (hp : 2 ≤ p) (k : Nat) (l : List Nat)
    (hz : 0 ∈ l) (hd : p^k ∣ mass p l) : k*(p-1)+1 ≤ l.length := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at hz
    | cons => simp
  | succ k ih =>
    obtain ⟨c,t,he,hl,hc⟩ := splitLevels p l
    rw [he, Nat.pow_succ'] at hd
    have hcdiv := (Nat.dvd_add_iff_left (Nat.dvd_mul_right p (mass p t))).mpr
      (Nat.dvd_trans (Nat.dvd_mul_right p (p^k)) hd)
    obtain ⟨d,hdc⟩ := hcdiv
    have hdpos : 0 < d := by
      specialize hc hz
      apply Classical.byContradiction; intro h
      have : d = 0 := by omega
      simp [this] at hdc
      omega
    rw [hdc, ← Nat.mul_add] at hd
    have hsmall := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) hd
    have hstep := ih (List.replicate d 0 ++ t) (by simp [Nat.ne_of_gt hdpos]) (by
      simpa [mass, List.map_replicate, List.sum_replicate_nat] using hsmall)
    rw [List.length_append, List.length_replicate] at hstep
    have hcost : d + (p-1) ≤ p*d := by
      have h := Nat.mul_le_mul_right (p-1) (show 1 ≤ d by omega)
      rw [Nat.mul_comm p d, show p = (p-1)+1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    rw [Nat.succ_mul]
    omega

theorem shiftExpansion (p N : Nat) (l : List (Nat × Nat))
    (h : ∀ t ∈ l, ∃ d : Nat, t.2 = 1 + p^(N+1)*d) :
    ∃ c, shifted p l = mass p (l.map Prod.fst) + p^(N+1)*c := by
  induction l with
  | nil => exact ⟨0, by simp [shifted, mass]⟩
  | cons t l ih =>
    obtain ⟨d,hd⟩ := h t (by simp)
    obtain ⟨c,hc⟩ := ih (fun i hi => h i (by simp [hi]))
    refine ⟨p^t.1*d + c, ?_⟩
    simp only [shifted, mass, List.map_cons, List.sum_cons] at *
    rw [hc, hd, Nat.mul_add, Nat.mul_one, Nat.mul_add (p^(N+1)),
        Nat.mul_left_comm (p^t.1) (p^(N+1)) d]
    omega

end Mixed
