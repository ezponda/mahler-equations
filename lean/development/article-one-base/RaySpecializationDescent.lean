import RayConvergentEvaluation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Numerical algebraic independence implies independence of the
analytic functions together with their univariate coordinate. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped Polynomial

set_option autoImplicit false
set_option maxHeartbeats 3700000

private theorem rayInjectiveOfPolynomialDescent {R S : Type} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (g : R →+* S) (x : S) (a : R) (nonzero : x ≠ g a)
    (event : ∀ P : R[X], Polynomial.eval₂RingHom g x P = 0 → P.eval a = 0) :
    Function.Injective (Polynomial.eval₂RingHom g x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P vanishes
  generalize size : P.natDegree = n
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_contra pn
    obtain ⟨Q, eq⟩ := Polynomial.dvd_iff_isRoot.mpr (event P vanishes)
    have Qn : Q ≠ 0 := fun h => pn (by simp [eq, h])
    have first : Polynomial.eval₂RingHom g x (Polynomial.X - Polynomial.C a) ≠ 0 := by
      rw [map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact sub_ne_zero.mpr nonzero
    have zeroQ : Polynomial.eval₂RingHom g x Q = 0 := by
      rw [eq, map_mul] at vanishes
      exact (mul_eq_zero.mp vanishes).resolve_left first
    have small : Q.natDegree < n := by
      rw [eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) Qn,
        Polynomial.natDegree_X_sub_C] at size
      omega
    exact Qn (ih _ small Q zeroQ rfl)

theorem raySpecializationDescent {J : Type} (f : J → Series) (conv : ∀ j, Converges (f j))
    (α : K) (inside : InDisc α)
    (independent : AlgebraicIndependent K (fun j => rayAnalyticSum (f j) (embed α))) :
    AlgebraicIndependent K (fun j : Option J => j.elim PowerSeries.X f) := by
  let R := MvPolynomial J K
  let A := rayConvergentSeries
  let xf (j : J) : A := ⟨f j, conv j⟩
  let e := eval₂Hom rayConvergentConstant xf
  let ev := rayEvaluateConvergent (embed α) inside.2
  let num := aeval (R := K) (fun j => rayAnalyticSum (f j) (embed α))
  let ex := Polynomial.eval₂RingHom e rayConvergentX
  have specializationCoeff : ev.comp e = num.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ev (e (C a)) = num (C a)
      rw [show e (C a) = rayConvergentConstant a from eval₂Hom_C _ _ _, aeval_C]
      exact rayEvaluateConvergent_C _ _ _
    · intro j
      change ev (e (X j)) = num (X j)
      rw [show e (X j) = xf j from eval₂Hom_X' _ _ _, aeval_X]
      rfl
  have specialization : ev.comp ex = num.toRingHom.comp (Polynomial.evalRingHom (C α)) := by
    apply Polynomial.ringHom_ext
    · intro a
      change ev (ex (Polynomial.C a)) = num ((Polynomial.C a).eval (C α))
      rw [show ex (Polynomial.C a) = e a from Polynomial.eval₂_C _ _, Polynomial.eval_C]
      exact DFunLike.congr_fun specializationCoeff a
    · change ev (ex Polynomial.X) = num (Polynomial.X.eval (C α))
      rw [show ex Polynomial.X = rayConvergentX from Polynomial.eval₂_X _ _,
        Polynomial.eval_X, aeval_C]
      exact rayEvaluateConvergent_X _ _
  have evalInj : Function.Injective ex := by
    apply rayInjectiveOfPolynomialDescent e rayConvergentX (C α)
    · intro eq
      have val : (PowerSeries.X : Series) = PowerSeries.C α := by
        rw [show e (C α) = rayConvergentConstant α from eval₂Hom_C _ _ _] at eq
        exact congrArg Subtype.val eq
      have impossible := congrArg (PowerSeries.coeff (R := K) 1) val
      simpa only [PowerSeries.coeff_one_X, PowerSeries.coeff_C, one_ne_zero, if_false] using impossible
    · intro P vanish
      apply independent
      have read := DFunLike.congr_fun specialization P
      change ev (ex P) = num (P.eval (C α)) at read
      rw [vanish, map_zero] at read
      simpa only [map_zero] using read.symm
  let E := optionEquivLeft K J
  have same : (rayConvergentSeries.subtype.comp ex).comp E.toRingHom =
      (aeval (R := K) (fun j : Option J => j.elim PowerSeries.X f)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change Subtype.val (ex (optionEquivLeft K J (C a))) = aeval (fun j : Option J => j.elim PowerSeries.X f) (C a)
      rw [optionEquivLeft_C, aeval_C]
      change Subtype.val (Polynomial.eval₂RingHom e rayConvergentX (Polynomial.C (C a))) = PowerSeries.C a
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact congrArg Subtype.val (eval₂Hom_C _ _ _)
    · intro j
      change Subtype.val (ex (optionEquivLeft K J (X j))) = aeval (fun j : Option J => j.elim PowerSeries.X f) (X j)
      rw [aeval_X]
      cases j with
      | none =>
        rw [optionEquivLeft_X_none]
        exact congrArg Subtype.val (Polynomial.eval₂_X e rayConvergentX)
      | some j =>
        rw [optionEquivLeft_X_some]
        change Subtype.val (Polynomial.eval₂RingHom e rayConvergentX (Polynomial.C (X j))) = f j
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact congrArg Subtype.val (eval₂Hom_X' _ _ _)
  change Function.Injective (aeval (R := K) (fun j : Option J => j.elim PowerSeries.X f)).toRingHom
  rw [← same]
  exact Subtype.val_injective.comp (evalInj.comp E.injective)

end ArticleI.Manuscript
