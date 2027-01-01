import Core.Kernel172
noncomputable section
namespace II172
open Polynomial Finset II131 II106
open scoped Classical
variable {K : Type} [Field K] [IsAlgClosed K] {p q d r : ℕ} [hp : Fact p.Prime] [CharP K p]
    {J : Type} [Fintype J] {A B : K[X]}

theorem box (p : ℕ) [Fact p.Prime] [CharP K p] (U V : J → K[X])
    (hu : ∀ j, (U j).eval 0 = 0 ∧ (U j).natDegree ≤ d)
    (hv : ∀ j, (V j).eval 0 = 0 ∧ (V j).natDegree ≤ d)
    (lt : d < Fintype.card J) :
    ∃ x : J → K, (∃ j, x j ≠ 0) ∧ ∑ j, (C (x j)*U j + C ((x j)^p)*V j) = 0 := by
  let M (i : Fin d) (j : J) := C ((U j).coeff (i.val+1))*X + C ((V j).coeff (i.val+1))*X^p
  have a (i j) : AdditiveEval (M i j) := by
    intro x y
    simp [M,add_pow_char];ring
  obtain ⟨y,_,⟨j,_,hj⟩,e⟩ := kernel p univ univ M a (by simpa)
  obtain ⟨z,hz⟩ : ∃ z, (y j).eval z ≠ 0 := by
    by_contra! h
    exact hj (Polynomial.funext fun z => by rw [h,eval_zero])
  refine ⟨fun i => (y i).eval z,⟨j,hz⟩,?_⟩
  ext n
  simp only [finsetSum_coeff,coeff_add,coeff_C_mul,coeff_zero]
  cases n with
  | zero => simp [coeff_zero_eq_eval_zero,fun j => (hu j).1,fun j => (hv j).1]
  | succ n =>
    by_cases h : n < d
    · have R := congrArg (Polynomial.eval z) (e ⟨n,h⟩ (mem_univ _))
      simp only [eval_finsetSum,eval_comp,M,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_zero] at R
      simpa only [mul_comm] using R
    · simp [fun j => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hu j).2
        (show d < n+1 by omega)),fun j => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (hv j).2 (show d < n+1 by omega))]

def op (p q : ℕ) (A B f : K[X]) :=
  f - A*f.comp (X^q) - B*(f.comp (X^q))^p

def passes (p q : ℕ) (A B : K[X]) (g : J → K[X]) :=
  ∀ c : J → K, (∃ j, c j ≠ 0) → ¬ ∃ f : RatFunc K, f.denom.eval 0 ≠ 0 ∧ f.num.eval 0 = 0 ∧
    f - rf A*sig q f - rf B*(sig q f)^p = ∑ j, rf (C (c j)*g j)

omit [IsAlgClosed K] [CharP K p] hp in
theorem degOp (hb : B ≠ 0) (hq : 0 < q) (hp : 1 < p)
    (ha : A.natDegree < B.natDegree + q*(p-1)) {f : K[X]} (hf : 0 < f.natDegree) :
    (op p q A B f).natDegree = B.natDegree + q*p*f.natDegree := by
  have z : (f.comp (X^q)).natDegree = f.natDegree*q := by rw [natDegree_comp,natDegree_X_pow]
  have n := ne_zero_of_natDegree_gt (z.symm ▸ Nat.mul_pos hf hq : 0 < (f.comp (X^q)).natDegree)
  have he : (B*(f.comp (X^q))^p).natDegree = B.natDegree + q*p*f.natDegree := by
    rw [natDegree_mul hb (pow_ne_zero _ n),natDegree_pow,z];ring
  unfold op
  rw [sub_eq_add_neg,natDegree_add_eq_right_of_natDegree_lt,natDegree_neg,he]
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  rw [natDegree_neg,he]
  have ht := Nat.mul_le_mul_right (q*(p-1)) hf
  have ht' := Nat.mul_le_mul_right f.natDegree hq
  have D : q*(p-1)*f.natDegree + f.natDegree*q = q*p*f.natDegree := by
    rw [mul_comm f.natDegree,← add_mul,← Nat.mul_succ,show (p-1).succ = p by omega]
  apply max_lt
  · nlinarith
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [z];nlinarith

omit [IsAlgClosed K] in
theorem opSum (A B : K[X]) (q : ℕ) (u : Fin r → K) :
    op p q A B (∑ i, C (u i)*X^(i.val+1)) =
    ∑ i, (C (u i)*(X^(i.val+1)-A*X^(q*(i.val+1))) + C ((u i)^p)*(-(B*X^(q*(i.val+1)*p)))) := by
  simp only [op,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,← pow_mul,
    sum_pow_char,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,← map_pow,← pow_mul]
  ring

omit [IsAlgClosed K] [CharP K p] hp in
theorem injSum (u : Fin r → K) (e : ∑ i, C (u i)*X^(i.val+1) = 0) (i : Fin r) : u i = 0 := by
  have E := congrArg (fun f : K[X] => f.coeff (i.val+1)) e
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero,Nat.add_right_cancel_iff,
    Fin.val_inj] at E
  simpa using E

theorem upper (hb : B ≠ 0) (hq : 0 < q)
    (ha : A.natDegree < B.natDegree + q*(p-1)) (g : J → K[X])
    (hg : ∀ j, (g j).eval 0 = 0 ∧ (g j).natDegree ≤ d) (pass : passes p q A B g)
    (hr : ∀ i : Fin r, B.natDegree + q*p*(i.val+1) ≤ d) :
    Fintype.card J + r ≤ d := by
  by_contra! h
  let U : J ⊕ Fin r → K[X] := Sum.elim (fun j => -g j)
    (fun i => X^(i.val+1)-A*X^(q*(i.val+1)))
  let V : J ⊕ Fin r → K[X] := Sum.elim (fun _ => 0)
    (fun i => -(B*X^(q*(i.val+1)*p)))
  have D (i : Fin r) : q*(i.val+1)*p = q*p*(i.val+1) := by ring
  have P (i : Fin r) := Nat.mul_pos hq (Nat.succ_pos i.val)
  have L (i : Fin r) : A.natDegree + q*(i.val+1) ≤ d := by
    have H := Nat.mul_le_mul_right (q*(p-1)) (Nat.succ_pos i.val)
    have E : q*(p-1)*(i.val+1) + q*(i.val+1) = q*p*(i.val+1) := by
      rw [← add_mul,← Nat.mul_succ,show (p-1).succ = p by have := hp.out.one_lt;omega]
    nlinarith [hr i]
  obtain ⟨x,⟨j,hj⟩,e⟩ := box p (d:=d) U V (by
    rintro (j|i)
    · simpa [U] using hg j
    · change (X^(i.val+1)-A*X^(q*(i.val+1))).eval 0 = (0:K) ∧ _
      constructor
      · simp [(P i).ne']
      · apply le_trans (natDegree_sub_le _ _)
        apply max_le
        · rw [natDegree_X_pow]
          have := L i
          have := Nat.mul_le_mul_right (i.val+1) hq
          omega
        · apply le_trans natDegree_mul_le
          rw [natDegree_X_pow];exact L i) (by
    rintro (j|i)
    · simp [V]
    · simp only [V,Sum.elim_inr,eval_neg,eval_mul,eval_pow,eval_X,
        zero_pow (Nat.mul_pos (P i) hp.out.pos).ne',mul_zero,neg_zero,natDegree_neg,true_and]
      apply le_trans natDegree_mul_le
      rw [natDegree_X_pow,D];exact hr i) (by simpa)
  let c (j : J) := x (.inl j)
  let u (i : Fin r) := x (.inr i)
  let f := ∑ i, C (u i)*X^(i.val+1)
  have E : op p q A B f = ∑ j, C (c j)*g j := by
    rw [Fintype.sum_sum_type] at e
    simp only [U,V,Sum.elim_inl,Sum.elim_inr,mul_zero,add_zero,mul_neg,sum_neg_distrib] at e
    unfold f
    rw [opSum]
    simp only [mul_neg]
    exact neg_add_eq_zero.mp e |>.symm
  have f0 : f.eval 0 = 0 := by simp [f,eval_finsetSum]
  by_cases n : ∃ j, c j ≠ 0
  · apply pass c n
    refine ⟨rf f,by simp [rf],by simp [rf,f0],?_⟩
    have H := congrArg (algebraMap K[X] (RatFunc K)) E
    simpa [op,rf,sig,map_sum] using H
  push Not at n
  have z : f = 0 := by
    by_contra nz
    have pos : 0 < f.natDegree := by
      by_contra! he
      apply nz
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he),coeff_zero_eq_eval_zero,f0,map_zero]
    have R := degOp hb hq hp.out.one_lt ha pos
    rw [E] at R
    simp only [n,map_zero,zero_mul,sum_const_zero,natDegree_zero] at R
    exact (Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos hq hp.out.pos) pos)).ne R
  cases j with
  | inl j => exact hj (n j)
  | inr i => exact hj (injSum u z i)
end II172
