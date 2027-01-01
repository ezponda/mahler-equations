import Core.Minimal127
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
namespace II129
open Polynomial
variable {K : Type} [Field K] [Infinite K]
theorem constant (P : K[X]) (h : ∀ a b, P.eval (a+b) = P.eval a + P.eval b)
    {i : ℕ} (hi : 0 < i) : hasseDeriv i P = C (P.coeff i) := by
  apply Polynomial.funext
  intro r
  have E : taylor r P = P + C (P.eval r) := by
    apply Polynomial.funext
    intro x
    simp [taylor_apply,eval_comp,h]
  rw [← taylor_coeff,E,coeff_add,coeff_C,ite_eq_right hi.ne',add_zero,eval_C]
theorem powers (p : ℕ) [Fact p.Prime] [CharP K p] (P : K[X])
    (h : ∀ a b, P.eval (a+b) = P.eval a + P.eval b)
    {n : ℕ} (hn : n ∈ P.support) : ∃ j : ℕ, n = p^j := by
  have a := mem_support_iff.mp hn
  have pos : 0 < n := by
    by_contra! e
    have H := h 0 0
    rw [zero_add] at H
    rw [Nat.eq_zero_of_le_zero e,coeff_zero_eq_eval_zero] at a
    exact a (add_left_cancel (show P.eval 0 + P.eval 0 = P.eval 0 + 0 by rw [← H, add_zero]))
  refine ⟨_,Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat pos ?_⟩
  intro i hi
  obtain ⟨l,u⟩ := Finset.mem_Icc.mp hi
  have E := congrArg (fun Q : K[X] => Q.coeff (n-i)) (constant P h l)
  simp only [hasseDeriv_coeff,Nat.sub_add_cancel (by omega : i ≤ n),coeff_C,
    ite_eq_right (by omega : n-i ≠ 0)] at E
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff K p _).mp ((mul_eq_zero.mp E).resolve_right a))
variable {I : Type} [DecidableEq I]
noncomputable def axis (P : MvPolynomial I K) (i : I) : K[X] :=
  MvPolynomial.aeval (Pi.single i (X : K[X])) P
omit [Infinite K] in
theorem axisEval (P : MvPolynomial I K) (i : I) (a : K) :
    (axis P i).eval a = MvPolynomial.eval (Pi.single i a) P := by
  induction P using MvPolynomial.induction_on with
  | C b => simp [axis,algebraMap_eq]
  | add P Q h g =>
    simp [axis] at *
    rw [h,g]
  | mul_X P j h =>
    unfold axis at *
    rw [map_mul,eval_mul,h,map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X]
    by_cases e : j = i <;> simp [e]
theorem decomposition [Fintype I] (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : AddSubgroup (I → K)) (P : MvPolynomial I K)
    (pos : 0 < P.totalDegree) (zero : ∀ x ∈ H, MvPolynomial.eval x P = 0)
    (least : ∀ Q : MvPolynomial I K, (∀ x ∈ H, MvPolynomial.eval x Q = 0) →
      Q.totalDegree < P.totalDegree → Q = 0) :
    (∀ x, MvPolynomial.eval x P = ∑ i, (axis P i).eval (x i)) ∧
    ∀ i n, n ∈ (axis P i).support → ∃ j : ℕ, n = p^j := by
  have E := II127.minimal H P pos zero least
  constructor
  · intro x
    simp only [axisEval]
    exact II127.separate P E x
  intro i n hn
  apply powers p _ _ hn
  intro a b
  simp only [axisEval,Pi.single_add]
  rw [← II127.evalTr,sub_eq_iff_eq_add'.mp (E _),map_add,MvPolynomial.eval_C]
