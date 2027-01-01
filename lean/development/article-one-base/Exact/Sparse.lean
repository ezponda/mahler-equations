import Exact.Pascal

/-! A gap criterion for rational series supported on powers of two and three.
The proof uses an explicit block of zeros and needs no zero-set theorem. -/
noncomputable section
namespace ArticleI
open PowerSeries

def Sparse (f : Series) :=
  ∀ n : ℕ, 0 < n → ∀ u : ℕ, 1 < u → u.Coprime 2 → u.Coprime 3 → u ∣ n → coeff n f = 0

theorem sparseGap (a d : ℕ) :
    ∃ T : ℕ, a < T ∧ ∀ i, 0 < i → i ≤ d →
      ∃ u : ℕ, 1 < u ∧ u.Coprime 2 ∧ u.Coprime 3 ∧ u ∣ T+i := by
  let L := (a+1)*d.factorial
  have large : a < L := Nat.le_mul_of_pos_right _ (Nat.factorial_pos d)
  refine ⟨6*L,by omega,?_⟩
  intro i hi hd
  obtain ⟨k,hk⟩ : i ∣ L := dvd_mul_of_dvd_right (Nat.dvd_factorial hi hd) _
  have kp : k ≠ 0 := by intro e; simp [e] at hk; omega
  refine ⟨6*k+1,by omega,?_,?_,i,?_⟩
  · exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  · exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  · rw [hk]; ring

theorem sparseRational {f : Series} (hs : Sparse f) (hr : f ∈ rational) :
    ∃ T : ℕ, ∀ n > T, coeff n f = 0 := by
  obtain ⟨N,D,h0,eq⟩ := hr
  obtain ⟨T,ht,gap⟩ := sparseGap N.natDegree D.natDegree
  refine ⟨T,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ T + D.natDegree
    · obtain ⟨u,hu,h2,h3,hd⟩ := gap (n-T) (by omega) (by omega)
      rw [Nat.add_sub_of_le hn.le] at hd
      exact hs n (by omega) u hu h2 h3 hd
    have e := congrArg (coeff n) eq
    rw [coeff_mul,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Finset.sum_eq_single_of_mem (0,n) (by simp)] at e
    · simp only [Polynomial.coeff_coe,Polynomial.coeff_zero_eq_eval_zero] at e
      exact (mul_eq_zero.mp e).resolve_left h0
    · rintro ⟨i,j⟩ hij hne
      simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hij hne
      by_cases hi : D.natDegree < i
      · simp [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      · simp [ih j (by omega) (by omega)]

theorem pascalCoeffEq {f : Series} (h : Pascal f) (n : ℕ) :
    coeff n f = (if n = 1 then 1 else 0) +
      (if 2 ∣ n then coeff (n/2) f else 0) + (if 3 ∣ n then coeff (n/3) f else 0) := by
  have e := congrArg (coeff n) h.2
  simp only [map_sub,V,coeff_mk,coeff_X] at e
  rw [← e]; ring

theorem pascalSparse {f : Series} (h : Pascal f) : Sparse f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn u hu h2 h3 hd
    have lt := Nat.le_of_dvd hn hd
    have step (d : ℕ) (gd : 1 < d) (hc : u.Coprime d) :
        (if d ∣ n then coeff (n/d) f else 0) = 0 := by
      split
      next he =>
        exact ih _ (Nat.div_lt_self hn gd)
          (Nat.div_pos (Nat.le_of_dvd hn he) (by omega)) u hu h2 h3
          (hc.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' he]; exact hd))
      next => rfl
    rw [pascalCoeffEq h,if_neg (show n ≠ 1 by omega),step 2 (by decide) h2,step 3 (by decide) h3]
    simp

theorem sparseRows {f : Series} (h : Pascal f) {m : ℕ} (c : Fin m → K) :
    Sparse (∑ i, c i • V (2^i.val) f) := by
  intro n hn u hu h2 h3 hd
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_smul,V,coeff_mk]
  split
  next he =>
    rw [pascalSparse h _ (Nat.div_pos (Nat.le_of_dvd hn he) (by positivity)) u hu h2 h3
      ((h2.pow_right _).dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' he]; exact hd)),smul_zero]
  next => exact smul_zero _

theorem oddThree (k : ℕ) : ¬2 ∣ 3^k :=
  fun h => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)

theorem pascalAtThree {f : Series} (h : Pascal f) (k : ℕ) : coeff (3^k) f = 1 := by
  induction k with
  | zero => rw [pascalCoeffEq h]; simp
  | succ k ih =>
    rw [pascalCoeffEq h,if_neg (show 3^(k+1) ≠ 1 by
      have := one_lt_pow₀ (show 1 < (3:ℕ) by decide) (Nat.succ_ne_zero k)
      omega),if_neg (oddThree _),pow_succ',if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by decide : 0 < 3),ih]
    simp

theorem pascalTriangular {f : Series} (h : Pascal f) (i j k : ℕ) (le : i ≤ j) :
    coeff (2^i*3^k) (V (2^j) f) = if j = i then 1 else 0 := by
  rw [V,coeff_mk]
  by_cases e : j = i
  · subst j
    simp [Nat.mul_div_cancel_left _ (by positivity : 0 < 2^i),pascalAtThree h]
  · have nd : ¬2^j ∣ 2^i*3^k := by
      intro hd
      have he := (pow_dvd_pow (2:ℕ) (by omega : i+1 ≤ j)).trans hd
      rw [pow_succ] at he
      exact oddThree k (Nat.dvd_of_mul_dvd_mul_left (by positivity) he)
    simp [e,nd]

theorem rowIndependent {f : Series} (h : Pascal f) (m : ℕ) :
    LinearIndependent K (fun i : Fin m => cl (V (2^i.val) f)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  by_contra hl
  have hr : ∑ i, c i • V (2^i.val) f ∈ rational := by
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl _ = 0
    rw [map_sum]
    simpa only [map_smul] using hc
  obtain ⟨T,hT⟩ := sparseRational (sparseRows h c) hr
  obtain ⟨i,hi,lt⟩ := Finset.exists_min_image (Finset.univ.filter (fun j => c j ≠ 0))
    Fin.val ⟨l,by simp [hl]⟩
  have big : T < 2^i.val * 3^T := lt_of_lt_of_le Nat.lt_two_pow_self
    (le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) T)
      (Nat.le_mul_of_pos_left _ (by positivity)))
  have eq := hT _ big
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at eq
  · rw [coeff_smul,pascalTriangular h _ _ _ le_rfl,if_pos rfl,smul_eq_mul,mul_one] at eq
    exact (Finset.mem_filter.mp hi).2 eq
  · intro j _ hj
    by_cases hz : c j = 0
    · simp [hz]
    have gt := lt j (by simp [hz])
    rw [coeff_smul,pascalTriangular h _ _ _ gt,if_neg (fun e => hj (Fin.ext e)),smul_zero]
end ArticleI
