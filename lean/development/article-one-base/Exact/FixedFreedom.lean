import Exact.TwistDegree

/-! No relation over rational germs on a fixed list independent
modulo rational functions. There is no quantitative assumption here. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical
variable {I : Type} [Fintype I] {p d : ℕ} {P : GermPoly I} {y : I → Series}

omit [Fintype I] in
theorem zeroPartials (h : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) := by
  apply limitedConstant
  intro m hm
  obtain ⟨i,a,rfl⟩ := splitExponent (show m ≠ 0 by intro t;simp [t] at hm)
  apply mul_right_cancel₀ (positiveDerivativeFactor a i)
  rw [← coeff_pderiv,h,MvPolynomial.coeff_zero, Finsupp.zero_apply,zero_mul]

theorem affineExclusion (li : LinearIndependent K (cl ∘ y)) (reg : regularPoly P)
    (ev : eval y P = 0) {a : Series} (nz : a ≠ 0) (ra : a ∈ rational)
    (c : I → K) (der : ∀ i, pderiv i P = C (c i • a)) : P = 0 := by
  let L : GermPoly I := ∑ i, C (c i • a) * X i
  have t (i : I) : pderiv i L = C (c i • a) := by
    unfold L
    rw [map_sum,sum_eq_single i]
    · rw [pderiv_C_mul,pderiv_X_self,mul_one]
    · intro j _ ne;rw [pderiv_C_mul,pderiv_X_of_ne ne,mul_zero]
    · simp
  have e : P-L = C ((P-L).coeff 0) :=
    zeroPartials fun i => by rw [map_sub,der,t,sub_self]
  have z : mvCoeff 0 L = 0 := by
    unfold L
    simp [coeff_sum,coeff_C_mul,coeff_X]
  rw [coeff_sub,z,sub_zero] at e
  have v := congrArg (eval y) e
  rw [map_sub,ev,zero_sub,eval_C] at v
  have h : eval y L = a * (∑ i, c i • y i) := by
    unfold L
    rw [map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,eval_C,eval_X,smul_mul_assoc,mul_smul_comm]
  have mem := rationalCancel ra nz (v := ∑ i, c i • y i)
    (by rw [← h];simpa [← v] using rational.neg_mem (reg 0))
  have g : cl (∑ i, c i • y i) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr mem
  have zero := Fintype.linearIndependent_iff.mp li c (by simpa using g)
  have f := zeroPartials (P:=P) (fun i => by rw [der,zero,zero_smul,map_zero])
  rw [f,eval_C] at ev
  rw [f,ev,map_zero]

omit [Fintype I] in
theorem crossInvariantDerivative (hp : p.Prime) {m : I →₀ ℕ} (nz : mvCoeff m P ≠ 0)
    (cross : ∀ g : Rot p, crossTwist g y P m = 0) (i : I) :
    ∃ c : K, eval y (pderiv i P) = c • mvCoeff m P := by
  apply fixedRatio hp nz
  intro g
  have e := congrArg (pderiv i) (cross g)
  rw [crossTwist,map_sub,pderiv_C_mul,pderiv_C_mul,twistDeriv,map_zero,sub_eq_zero] at e
  have z := congrArg (eval y) e
  rw [map_mul,map_mul,eval_C,eval_C,twistValue,mul_comm (rotate g _)] at z
  exact z

theorem fixedFreedomBound (hp : p.Prime) (fix : ∀ i, y i ∈ fixedMod p)
    (li : LinearIndependent K (cl ∘ y)) (h : limited d P) (reg : regularPoly P)
    (ev : eval y P = 0) : P = 0 := by
  induction d generalizing P with
  | zero =>
    have e := limitedConstant h
    rw [e,eval_C] at ev
    rw [e,ev,map_zero]
  | succ d ih =>
    suffices ∀ n : ℕ, ∀ Q : GermPoly I, (topSet (d+1) Q).card = n →
        limited (d+1) Q → regularPoly Q → eval y Q = 0 → Q = 0 from this _ _ rfl h reg ev
    intro n
    induction n using Nat.strong_induction_on with
    | h n lower =>
      intro Q size bd a z
      by_cases empty : topSet (d+1) Q = ∅
      · exact ih (limitedOfEmpty bd empty) a z
      obtain ⟨m,hm⟩ := nonempty_iff_ne_empty.mpr empty
      have nz := mem_support_iff.mp (mem_filter.mp hm).1
      have cross (g : Rot p) : crossTwist g y Q m = 0 := by
        apply lower _ ((crossSmaller g y bd hm).trans_eq size) _ rfl (crossLimited g y bd)
        · exact regularSub (regularMul (regularConst (a m)) (twistRegular g fix a))
            (regularMul (regularConst (rotateRational g (a m))) a)
        · rw [crossTwist,map_sub,map_mul,map_mul,twistValue,z,map_zero,mul_zero,mul_zero,sub_zero]
      choose c der using crossInvariantDerivative hp nz cross
      apply affineExclusion li a z nz (a m) c
      intro i
      apply sub_eq_zero.mp
      apply ih _ (regularSub (regularDeriv i a) (regularConst (rational.smul_mem _ (a m))))
      · rw [map_sub,eval_C,der,sub_self]
      intro u lt
      have ne : u ≠ 0 := by intro e;simp [e] at lt
      rw [coeff_sub,limitedDeriv bd i u lt,coeff_C,if_neg (Ne.symm ne),sub_zero]

theorem fixedFreedom (hp : p.Prime) (fix : ∀ i, y i ∈ fixedMod p)
    (li : LinearIndependent K (cl ∘ y)) (reg : regularPoly P)
    (ev : eval y P = 0) : P = 0 := by
  apply fixedFreedomBound hp fix li (d:=P.support.sup Finsupp.degree) _ reg ev
  intro a t
  by_contra v
  exact t.not_ge (le_sup (mem_support_iff.mpr v))
end ArticleI
