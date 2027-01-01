import Core.Cycle248
noncomputable section
namespace II249
open Finset II248
def g (q : ℕ) := q.primeFactors.gcd (fun p => q.factorization p)
def Q (q : ℕ) := ∏ p ∈ q.primeFactors, p^(q.factorization p / g q)
def part (q n : ℕ) := ∏ p ∈ q.primeFactors, p^(n.factorization p)
variable {q m n : ℕ}
theorem base (hq : 2 ≤ q) : Q q ^ g q = q := by
  rw [Q,← Finset.prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : q ≠ 0)]
  apply prod_congr rfl
  intro p hp
  rw [← pow_mul,Nat.div_mul_cancel (show g q ∣ q.factorization p from gcd_dvd hp)]
theorem pg (hq : 2 ≤ q) : 0 < g q := by
  by_contra! h
  have H := base hq
  rw [show g q = 0 by omega,pow_zero] at H
  omega
theorem oriented (hq : 2 ≤ q) (hm : 0 < m) (hn : 0 < n)
    (k j : ℕ) (hk : 0 < k) (eq : m^k = n^k*q^j) :
    ∃ r : ℕ, m = n*Q q^r ∧ part q m = part q n * Q q^r := by
  have H (p : ℕ) : k * m.factorization p = k * n.factorization p + j * q.factorization p := by
    have e := congrArg (fun z : ℕ => z.factorization p) eq
    simpa only [Nat.factorization_mul (pow_ne_zero _ hn.ne') (pow_ne_zero _ (by omega : q ≠ 0)),
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using e
  have dvd : k ∣ q.primeFactors.gcd (fun p => j*q.factorization p) := by
    apply Finset.dvd_gcd
    intro p _
    apply (Nat.dvd_add_right (dvd_mul_right k (n.factorization p))).mp
    rw [← H]
    exact dvd_mul_right _ _
  rw [Finset.gcd_mul_left] at dvd
  have dvd : k ∣ j * g q := by simpa [g] using dvd
  obtain ⟨r,hr⟩ := dvd
  have E : m = n*Q q^r := by
    apply Nat.pow_left_injective hk.ne'; dsimp only
    rw [eq,mul_pow,← pow_mul,mul_comm r,← hr,mul_comm j (g q),pow_mul,base hq]
  refine ⟨r,E,?_⟩
  apply Nat.pow_left_injective hk.ne'; dsimp only
  rw [mul_pow,← pow_mul,mul_comm r,← hr,mul_comm j (g q),pow_mul,base hq]
  unfold part
  conv_rhs => rhs; lhs; rw [Nat.prod_primeFactors_pow_factorization (by omega : q ≠ 0)]
  rw [← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,mul_comm _ k,H,mul_comm k,mul_comm j]
def Separate (q m n : ℕ) := ∀ r : ℕ,
  part q m = part q n * Q q^r ∨ part q n = part q m * Q q^r → part q m = part q n
theorem prim (hq : 2 ≤ q) : 1 < Q q := by
  by_contra! h
  have E := Nat.pow_le_pow_left h (g q)
  rw [base hq,one_pow] at E
  omega
theorem equal (hq : 2 ≤ q) (hm : 0 < m) (hn : 0 < n) (tor : Torsion q m n)
    (sep : Separate q m n) : m = n := by
  have step (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (k i j : ℕ)
      (hk : 0 < k) (eq : a^k*q^i = b^k*q^j) (le : i ≤ j) (sp : Separate q a b) : a = b := by
    have H : a^k = b^k*q^(j-i) := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < q) i)
      rw [eq,mul_assoc,← pow_add,Nat.sub_add_cancel le]
    obtain ⟨r,E,R⟩ := oriented hq ha hb k _ hk H
    have P : 0 < part q b := Finset.prod_pos (fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    have one := Nat.eq_of_mul_eq_mul_left P (R.symm.trans ((sp r (.inl R)).trans (mul_one _).symm))
    rw [E,one,mul_one]
  obtain ⟨k,i,j,h,e⟩ := tor
  rcases le_total i j with l|l
  · exact step m n hm hn k i j h e l sep
  exact (step n m hn hm k j i h e.symm l (fun r H => (sep r H.symm).symm)).symm
theorem indiv (hm : ¬ Q q ∣ m) (hn : ¬ Q q ∣ n) (hq : 2 ≤ q)
    (pm : 0 < m) (pn : 0 < n) (tor : Torsion q m n) : m = n := by
  apply equal hq pm pn tor
  have dvd (a : ℕ) (ha : 0 < a) : part q a ∣ a := by
    unfold part
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization ha.ne']
    let U := q.primeFactors ∪ a.primeFactors
    have e : (∏ p ∈ a.primeFactors, p^a.factorization p) = ∏ p ∈ U, p^a.factorization p := by
      apply Finset.prod_subset Finset.subset_union_right
      intro p _ hp
      simp [Finsupp.notMem_support_iff.mp (show p ∉ a.factorization.support from hp)]
    rw [e]
    exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
  intro r H
  by_cases z : r = 0
  · simpa [z,or_comm,eq_comm] using H
  rcases H with h|h
  · exact False.elim (hm ((dvd_pow_self _ z).trans ((dvd_mul_left _ _).trans (h ▸ dvd m pm))))
  exact False.elim (hn ((dvd_pow_self _ z).trans ((dvd_mul_left _ _).trans (h ▸ dvd n pn))))
end II249
