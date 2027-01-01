import Core.Exclude141
namespace II131.AdditiveEval
open Polynomial
variable {K : Type} [Field K] {P Q : K[X]}
theorem zero : AdditiveEval (0 : K[X]) := by intro x y; simp
theorem id : AdditiveEval (X : K[X]) := by intro x y; simp
theorem origin (h : AdditiveEval P) : P.eval 0 = 0 := by
  have e := h 0 0
  rw [zero_add] at e
  exact add_left_cancel (show P.eval 0 + P.eval 0 = P.eval 0 + 0 by rw [← e,add_zero])
theorem plus (h : AdditiveEval P) (k : AdditiveEval Q) : AdditiveEval (P+Q) := by
  intro x y
  rw [eval_add,h,k,eval_add,eval_add]
  ring
theorem minus (h : AdditiveEval P) (k : AdditiveEval Q) : AdditiveEval (P-Q) := by
  intro x y
  rw [eval_sub,h,k,eval_sub,eval_sub]
  ring
theorem after (h : AdditiveEval P) (k : AdditiveEval Q) : AdditiveEval (P.comp Q) := by
  intro x y
  rw [eval_comp,k,h,eval_comp,eval_comp]
theorem term (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (c : K) :
    AdditiveEval (C c * X^(p^n)) := by
  intro x y
  simp only [eval_mul,eval_C,eval_pow,eval_X,add_pow_char_pow,mul_add]
theorem positive (h : AdditiveEval P) (ne : P ≠ 0) : 0 < P.natDegree := by
  by_contra! e
  exact ne ((eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero e)).trans
    (by rw [coeff_zero_eq_eval_zero,h.origin,map_zero]))
variable [Infinite K]
theorem rightAdd (h : AdditiveEval P) (A B : K[X]) :
    P.comp (A+B) = P.comp A + P.comp B := by
  apply Polynomial.funext
  intro x
  rw [eval_comp,eval_add,h,eval_add,eval_comp,eval_comp]
theorem rightSub (h : AdditiveEval P) (A B : K[X]) :
    P.comp (A-B) = P.comp A - P.comp B := by
  rw [eq_sub_iff_add_eq,← h.rightAdd,sub_add_cancel]
theorem step (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : AdditiveEval P) (b : AdditiveEval Q) (pn : P ≠ 0) (qn : Q ≠ 0)
    (le : Q.natDegree ≤ P.natDegree) :
    ∃ T : K[X], AdditiveEval T ∧ (P - T.comp Q).natDegree < P.natDegree := by
  obtain ⟨i,hi⟩ := II129.powers p P a (natDegree_mem_support_of_nonzero pn)
  obtain ⟨j,hj⟩ := II129.powers p Q b (natDegree_mem_support_of_nonzero qn)
  have ji := (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp (hj ▸ hi ▸ le : p^j ≤ p^i)
  have eq : (Q^(p^(i-j))).natDegree = P.natDegree := by
    rw [natDegree_pow,hj,hi,← pow_add,Nat.sub_add_cancel ji]
  obtain ⟨c,hc⟩ := II131.cancel (Q^(p^(i-j))) P (eq.symm ▸ a.positive pn) eq.ge
  exact ⟨_,term p (i-j) c,by rw [mul_comp,C_comp,pow_comp,X_comp]; rwa [eq] at hc⟩
end II131.AdditiveEval
namespace II142
open Polynomial II131
variable {K : Type} [Field K] [Infinite K] {P Q U V : K[X]}
structure Common (P Q U V : K[X]) : Prop where
  left : AdditiveEval U
  right : AdditiveEval V
  some : U ≠ 0 ∨ V ≠ 0
  slope : U.coeff 1 ≠ 0 ∨ V.coeff 1 ≠ 0
  rel : U.comp P = V.comp Q
  universal : ∀ A B : K[X], AdditiveEval A → AdditiveEval B → A.comp P = B.comp Q →
    ∃ T : K[X], AdditiveEval T ∧ A = T.comp U ∧ B = T.comp V
omit [Infinite K] in
theorem Common.symm (e : Common P Q U V) : Common Q P V U := by
  refine ⟨e.right,e.left,e.some.symm,e.slope.symm,e.rel.symm,?_⟩
  intro A B a b h
  obtain ⟨T,t,u,v⟩ := e.universal B A b a h.symm
  exact ⟨T,t,v,u⟩
theorem Common.back {S : K[X]} (s : AdditiveEval S) (e : Common (P-S.comp Q) Q U V) :
    Common P Q U (V+U.comp S) := by
  refine ⟨e.left,e.right.plus (e.left.after s),?_,?_,?_,?_⟩
  · rcases e.some with u|v
    · exact Or.inl u
    by_cases h : U = 0
    · right; simpa [h] using v
    exact Or.inl h
  · by_cases h : U.coeff 1 = 0
    · right
      rw [coeff_add,II133.slope _ _ s.origin,h,mul_zero,add_zero]
      exact e.slope.resolve_left (not_not.mpr h)
    exact Or.inl h
  · have r := e.rel
    rw [e.left.rightSub,← comp_assoc,sub_eq_iff_eq_add] at r
    rw [add_comp,r]
  intro A B a b h
  have E : A.comp (P-S.comp Q) = (B-A.comp S).comp Q := by
    rw [a.rightSub,h,sub_comp,comp_assoc]
  obtain ⟨T,t,u,v⟩ := e.universal _ _ a (b.minus (a.after s)) E
  refine ⟨T,t,u,?_⟩
  rw [t.rightAdd,← comp_assoc,← u,← v,sub_add_cancel]
omit [Infinite K] in
theorem base (q : AdditiveEval Q) (qn : Q ≠ 0) : Common 0 Q X 0 := by
  refine ⟨.id,.zero,Or.inl X_ne_zero,Or.inl (by simp),by simp,?_⟩
  intro A B a b h
  rw [comp_zero,a.origin,map_zero] at h
  refine ⟨A,a,by simp,?_⟩
  rw [comp_zero,a.origin,map_zero]
  by_contra bn
  have t := Nat.mul_pos (b.positive bn) (q.positive qn)
  rw [← natDegree_comp,← h,natDegree_zero] at t
  omega
theorem common {P Q : K[X]} (p : ℕ) [Fact p.Prime] [CharP K p] (a : AdditiveEval P) (b : AdditiveEval Q)
    (ne : P ≠ 0 ∨ Q ≠ 0) : ∃ U V, Common P Q U V := by
  by_cases pn : P = 0
  · subst P; exact ⟨_,_,base b (ne.resolve_left (by simp))⟩
  by_cases qn : Q = 0
  · subst Q; exact ⟨_,_,(base a pn).symm⟩
  rcases le_total Q.natDegree P.natDegree with le|le
  · obtain ⟨T,t,h⟩ := a.step p b pn qn le
    obtain ⟨U,V,e⟩ := common p (a.minus (t.after b)) b (Or.inr qn)
    exact ⟨_,_,Common.back t e⟩
  · obtain ⟨T,t,h⟩ := b.step p a qn pn le
    obtain ⟨U,V,e⟩ := common p (b.minus (t.after a)) a (Or.inr pn)
    exact ⟨_,_,(Common.back t e).symm⟩
termination_by P.natDegree + Q.natDegree
decreasing_by all_goals omega
