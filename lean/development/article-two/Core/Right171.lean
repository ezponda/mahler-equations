import Core.Rigid168
namespace II171
open Polynomial II131 II140 II142 II143 II144
variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {P Q A B : K[X]}

omit [IsAlgClosed K] in
theorem poscomp (a : AdditiveEval P) (b : AdditiveEval Q) (pn : P ≠ 0) (qn : Q ≠ 0) :
    P.comp Q ≠ 0 := ne_zero_of_natDegree_gt (by
  rw [natDegree_comp]; exact Nat.mul_pos (a.positive pn) (b.positive qn))

theorem divideRight (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (a : AdditiveEval P) (b : AdditiveEval Q) (pn : P ≠ 0) (qn : Q ≠ 0)
    (le : Q.natDegree ≤ P.natDegree) :
    ∃ T : K[X], AdditiveEval T ∧ (P - Q.comp T).natDegree < P.natDegree := by
  obtain ⟨i,hi⟩ := II129.powers p P a (natDegree_mem_support_of_nonzero pn)
  obtain ⟨j,hj⟩ := II129.powers p Q b (natDegree_mem_support_of_nonzero qn)
  have ji := (pow_le_pow_iff_right₀ hp.out.one_lt).mp (hj ▸ hi ▸ le : p^j ≤ p^i)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (P.leadingCoeff / Q.leadingCoeff)
    (b.positive qn)
  have nz := leadingCoeff_ne_zero.mpr qn
  have cn : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (b.positive qn).ne'] at hc
    exact div_ne_zero (leadingCoeff_ne_zero.mpr pn) nz hc.symm
  let T : K[X] := C c * X^(p^(i-j))
  have dt : T.natDegree = p^(i-j) := by unfold T; rw [natDegree_C_mul cn,natDegree_X_pow]
  have lt : T.leadingCoeff = c := by simp [T,leadingCoeff_mul]
  have eq : (Q.comp T).natDegree = P.natDegree := by
    rw [natDegree_comp,dt,hj,hi,← pow_add,Nat.add_sub_of_le ji]
  refine ⟨T,.term p _ _,?_⟩
  have lc : (Q.comp T).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [dt];exact pow_ne_zero _ hp.out.ne_zero),lt,hc,
      mul_div_cancel₀ _ nz]
  have H := natDegree_sub_le P (Q.comp T)
  rw [eq,max_self] at H
  apply lt_of_le_of_ne H
  intro e
  have z : P-Q.comp T = 0 := leadingCoeff_eq_zero.mp (by
    rw [← coeff_natDegree,e,coeff_sub,coeff_natDegree,← eq,coeff_natDegree,lc,sub_self])
  rw [z,natDegree_zero] at e
  exact (a.positive pn).ne e

theorem right {P Q : K[X]} (p : ℕ) [Fact p.Prime] [CharP K p] (a : AdditiveEval P) (b : AdditiveEval Q)
    (pn : P ≠ 0) (qn : Q ≠ 0) :
    ∃ A B : K[X], AdditiveEval A ∧ AdditiveEval B ∧ A ≠ 0 ∧ B ≠ 0 ∧ P.comp A = Q.comp B := by
  rcases le_total Q.natDegree P.natDegree with le|le
  · obtain ⟨T,t,h⟩ := divideRight p a b pn qn le
    by_cases hz : P - Q.comp T = 0
    · have e := sub_eq_zero.mp hz
      have tn : T ≠ 0 := by
        rintro rfl
        rw [comp_zero,b.origin,map_zero] at e
        exact pn e
      exact ⟨X,T,.id,t,X_ne_zero,tn,by rw [comp_X,e]⟩
    obtain ⟨A,B,aa,bb,an,_,e⟩ := right p (a.minus (b.after t)) b hz qn
    rw [sub_comp,comp_assoc,sub_eq_iff_eq_add,← b.rightAdd] at e
    have bn : B + T.comp A ≠ 0 := by
      intro z
      rw [z,comp_zero,b.origin,map_zero] at e
      exact poscomp a aa pn an e
    exact ⟨A,_,aa,bb.plus (t.after aa),an,bn,e⟩
  · obtain ⟨T,t,h⟩ := divideRight p b a qn pn le
    by_cases hz : Q - P.comp T = 0
    · have e := sub_eq_zero.mp hz
      have tn : T ≠ 0 := by
        rintro rfl
        rw [comp_zero,a.origin,map_zero] at e
        exact qn e
      exact ⟨T,X,t,.id,tn,X_ne_zero,by rw [comp_X,e]⟩
    obtain ⟨A,B,aa,bb,an,_,e⟩ := right p (b.minus (a.after t)) a hz pn
    rw [sub_comp,comp_assoc,sub_eq_iff_eq_add,← a.rightAdd] at e
    have bn : B + T.comp A ≠ 0 := by
      intro z
      rw [z,comp_zero,a.origin,map_zero] at e
      exact poscomp b aa qn an e
    exact ⟨_,A,bb.plus (t.after aa),aa,bn,an,e.symm⟩
termination_by P.natDegree + Q.natDegree
decreasing_by all_goals omega
end II171
