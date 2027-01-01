import Core.Ray247
noncomputable section
namespace II248
open II246 II247 II176 Finset
variable {k : Type} [Field k] [IsAlgClosed k] (f : kˣ →* ℂ) {m n q r : ℕ}
theorem reduce (hq : 2 ≤ q) (n : ℕ) (hn : 0 < n) :
    ∃ r j : ℕ, ¬ q ∣ r ∧ n = q^j*r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : q ∣ n
    · obtain ⟨r,j,hr,e⟩ := ih (n/q) (Nat.div_lt_self hn hq)
        (Nat.div_pos (Nat.le_of_dvd hn h) (by omega))
      exact ⟨r,j+1,hr,by rw [pow_succ',mul_assoc,← e,Nat.mul_div_cancel' h]⟩
    exact ⟨n,0,h,by simp⟩
theorem unique (hq : 2 ≤ q) (hm : 0 < m) (hr : 0 < r)
    {i j a b : ℕ} (ha : ¬ q ∣ a) (hb : ¬ q ∣ b)
    (A : q^i*r = m*a) (B : q^j*r = m*b) : i = j := by
  have one (i j a b : ℕ) (A : q^i*r = m*a) (B : q^j*r = m*b) (h : i < j) : q ∣ b := by
    have e : b = q^(j-i)*a := by
      apply Nat.eq_of_mul_eq_mul_left hm
      rw [← B,mul_left_comm,← A,← mul_assoc,← pow_add,Nat.sub_add_cancel h.le]
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  exact le_antisymm (le_of_not_gt fun h => ha (one _ _ _ _ B A h))
    (le_of_not_gt fun h => hb (one _ _ _ _ A B h))
def ray (q r : ℕ) (d : kˣ →₀ ℚ) (N : ℕ) :=
  ∑ j ∈ range (N+1), psi f d (q^j*r)
theorem point (inj : Function.Injective f) (hm : 0 < m)
    (card : Nat.card (rootsOfUnity m k) = m) (d : kˣ →₀ ℚ) (hd : W q d = 0)
    (t : ℕ) (nz : psi f (pull m d) t ≠ 0) :
    ∃ a : ℕ, ¬ q ∣ a ∧ t = m*a ∧ psi f (pull m d) t = psi f d a := by
  by_cases h : m ∣ t
  · obtain ⟨a,rfl⟩ := h
    have e : psi f (pull m d) (m*a) = psi f d a := by
      unfold psi
      rw [II247.image f hm card,Nat.cast_mul,mul_div_mul_left _ _ (by exact_mod_cast hm.ne')]
    refine ⟨a,?_,rfl,e⟩
    rintro ⟨v,rfl⟩
    apply nz
    rw [e,psi,← push,hd]
    simp [hat]
  exact False.elim (nz (by simp [psi,cancel f inj hm card d h]))
theorem single (inj : Function.Injective f) (hq : 2 ≤ q) (hr : 0 < r) (hm : 0 < m)
    (card : Nat.card (rootsOfUnity m k) = m) (d : kˣ →₀ ℚ) (hd : W q d = 0)
    (a i : ℕ) (ha : ¬ q ∣ a) (A : q^i*r = m*a) (N : ℕ) (le : i ≤ N) :
    ray f q r (pull m d) N = psi f d a := by
  rw [ray,sum_eq_single_of_mem i (mem_range.mpr (by omega)),A,psi,psi,
    II247.image f hm card,Nat.cast_mul,mul_div_mul_left _ _ (by exact_mod_cast hm.ne')]
  intro j _ ne
  by_contra nz
  obtain ⟨b,hb,B,_⟩ := point f inj hm card d hd _ nz
  exact ne (unique hq hm hr hb ha B A)
theorem compare (inj : Function.Injective f) (unit : ∀ x, ‖f x‖ = 1)
    (hq : 2 ≤ q) (cq : Nat.card (rootsOfUnity q k) = q)
    (hm : 0 < m) (cm : Nat.card (rootsOfUnity m k) = m)
    (hn : 0 < n) (cn : Nat.card (rootsOfUnity n k) = n)
    (d : kˣ →₀ ℚ) (hd : W q d = 0) (v : ℚ) (u : kˣ →₀ ℚ)
    (e : pull m d - v • pull n d = pull q u - u)
    (a : ℕ) (nz : psi f d a ≠ 0) :
    ∃ b i j : ℕ, m*a*q^j = n*b*q^i ∧ psi f d a = (v:ℂ)*psi f d b := by
  have ha : ¬ q ∣ a := by
    rintro ⟨z,rfl⟩
    apply nz
    rw [psi,← push,hd]
    simp [hat]
  have pa : 0 < a := Nat.pos_of_ne_zero (fun z => ha (z ▸ dvd_zero q))
  obtain ⟨r,i,hr,A⟩ := reduce hq _ (Nat.mul_pos hm pa)
  have pr : 0 < r := Nat.pos_of_ne_zero (fun z => hr (z ▸ dvd_zero q))
  have E (N : ℕ) (le : i ≤ N) :
      psi f d a - (v:ℂ)*ray f q r (pull n d) N = -psi f u (q^N*r) := by
    rw [← single f inj hq pr hm cm d hd a i ha A.symm N le,← tel f inj hq cq hr u,← e]
    unfold ray
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    rw [psi,psi,psi,II247.sub,II247.scale,sub_div,mul_div_assoc]
  have live : ∃ j, psi f (pull n d) (q^j*r) ≠ 0 := by
    by_contra! h
    apply nz
    exact forced f unit hq pr u _ i (fun N le => by simpa [ray,h] using E N le)
  obtain ⟨j,hj⟩ := live
  obtain ⟨b,hb,B,_⟩ := point f inj hn cn d hd _ hj
  refine ⟨b,i,j,?_,sub_eq_zero.mp (forced f unit hq pr u _ (max i j) ?_)⟩
  · rw [A,← B]; ring
  intro N hN
  rw [← single f inj hq pr hn cn d hd b j hb B N (by omega)]
  exact E N (by omega)
end II248
