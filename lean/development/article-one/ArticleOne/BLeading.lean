import ArticleOne.BEliminate
noncomputable section
namespace I6B.Elim
open ArticleI
open scoped Classical
variable {A : Type} [CommRing A] [Algebra K A]
variable {a m k r l d H h : ℕ}

theorem coeff_prod {V : Vars A a m k} (c : Fin k → A)
    (hc : ∀ i, c i ∈ box V h d 0 0) (s : Finset (Fin k)) :
    ∏ i ∈ s, c i ∈ box V (s.card*h) (s.card*d) 0 0 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    apply Submodule.subset_span
    exact ⟨⟨0,0,0,0⟩,by simp [Fits,wt],by simp [Vars.term]⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,mul_comm (c i),
      Nat.succ_mul,Nat.succ_mul]
    simpa only [add_zero] using box_mul ih (hc i)

theorem private_power (V : Vars A a m k) (i : Fin k) (n : ℕ) :
    V.u i ^ n ∈ box V 0 0 n n := by
  apply Submodule.subset_span
  refine ⟨⟨0,0,0,Pi.single i n⟩,by simp [Fits,wt,Pi.single_apply],?_⟩
  simp only [Vars.term,pow_zero,Pi.zero_apply,Finset.prod_const_one,one_mul]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ ne; simp [ne]
  simp

theorem private_mem (V : Vars A a m k) (i : Fin k) : V.u i ∈ box V 0 0 1 1 := by
  simpa only [pow_one] using private_power V i 1

theorem free_mem (V : Vars A a m k) (i : Fin m) : V.w i ∈ box V 0 0 1 1 := by
  apply Submodule.subset_span
  refine ⟨⟨0,0,Pi.single i 1,0⟩,by simp [Fits,wt,Pi.single_apply],?_⟩
  simp only [Vars.term,pow_zero,Pi.zero_apply,Finset.prod_const_one,one_mul,mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ ne; simp [ne]
  simp

theorem pad {V : Vars A a m k} (c : Fin k → A)
    (hc : ∀ i, c i ∈ box V h d 0 0) (i : Fin k) (n : ℕ) (hn : 0 < n) (le : n ≤ d)
    (rel : c i * V.u i^n ∈ box V h d n (n-1)) :
    (∏ j, c j) * V.u i^d ∈ box V (k*h) (k*d) d (d-1) := by
  let s := Finset.univ.erase i
  have E : s.card+1 = k := by
    rw [Finset.card_erase_add_one (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  have z := box_mul (coeff_prod c hc s) (box_mul rel (private_power V i (d-n)))
  rw [add_zero,add_zero,zero_add,zero_add,Nat.add_sub_of_le le,
    show n-1+(d-n) = d-1 by omega,← Nat.succ_mul,← Nat.succ_mul,Nat.succ_eq_add_one,E,
    mul_assoc (c i),← pow_add,Nat.add_sub_of_le le,← mul_assoc] at z
  rwa [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem prepared (V : Vars A a (R r k) k) (X : Fin (L r k) → A)
    (hr : 0 < r) (hd : 0 < d) (hk : k = 2*(a+r))
    (hx : ∀ i, X i ∈ box V 0 0 1 1)
    (c : Fin k → A) (hc : ∀ i, c i ∈ box V h d 0 0)
    (rel : ∀ i, ∃ n, 0 < n ∧ n ≤ d ∧ c i * V.u i^n ∈ box V h d n (n-1)) :
    ∃ B : MvPolynomial (Fin (L r k)) (Polynomial K),
      B ≠ 0 ∧ B.totalDegree ≤ ell r k d ∧
      (∀ s, (B.coeff s).natDegree ≤ k*ell r k d*h) ∧
      (∏ i, c i)^(ell r k d) * plug V.z X B = 0 := by
  have H := coeff_prod c hc Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at H
  apply eliminate V X hr hd hk hx _ H
  intro i
  obtain ⟨n,p,q,z⟩ := rel i
  exact pad c hc i n p q z
end I6B.Elim
