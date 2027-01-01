import Core.Jets139
import Mathlib.Algebra.Polynomial.Expand
noncomputable section
namespace II140
open Polynomial II131
variable {K : Type} [Field K] [Infinite K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
def block (p : ℕ) (a b : K) := C a * X + C b * X^p
theorem split (P : K[X]) (h : AdditiveEval P) (a b : K) (n : ℕ) :
    P.comp (block n a b) = P.comp (C a * X) + expand K n (P.comp (C b * X)) := by
  apply Polynomial.funext
  intro t
  simp only [block,expand_eq_comp_X_pow,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_pow,h _ _]
omit [Infinite K] in
theorem outer (P : K[X]) (σ : K ≃+* K) (l m : K) (i : ℕ) :
    ((block p l m).comp (P.map σ.toRingHom)).coeff i =
    l*σ (P.coeff i) + m * (if p ∣ i then σ (P.coeff (i/p)) else 0)^p := by
  rw [block,add_comp,mul_comp,mul_comp,C_comp,C_comp,X_comp,pow_comp,X_comp,
    ← map_frobenius_expand,coeff_add,coeff_C_mul,coeff_C_mul,coeff_map,coeff_map,coeff_expand hp.out.pos]
  simp only [coeff_map,frobenius_def]
  rfl
theorem read (P F : K[X]) (σ : K ≃+* K) (a b d l m : K)
    (h : AdditiveEval P)
    (e : P.comp (block p a b) + F.comp (C d * X) = (block p l m).comp (P.map σ.toRingHom))
    (i : ℕ) :
    P.coeff i*a^i + (if p ∣ i then P.coeff (i/p)*b^(i/p) else 0) + F.coeff i*d^i =
      l*σ (P.coeff i) + m*(if p ∣ i then σ (P.coeff (i/p)) else 0)^p := by
  rw [split P h] at e
  have E := congrArg (fun U : K[X] => U.coeff i) e
  simpa only [coeff_add,comp_C_mul_X_coeff,coeff_expand hp.out.pos,outer] using E
theorem first (P F : K[X]) (σ : K ≃+* K) (a b d l m : K)
    (h : AdditiveEval P)
    (e : P.comp (block p a b) + F.comp (C d * X) = (block p l m).comp (P.map σ.toRingHom))
    (i : ℕ) (pos : 0 < i) (low : ∀ j < i, P.coeff j = 0) :
    P.coeff i*a^i + F.coeff i*d^i = l*σ (P.coeff i) := by
  have E := read P F σ a b d l m h e i
  simpa [low _ (Nat.div_lt_self pos hp.out.one_lt),zero_pow hp.out.ne_zero] using E
theorem nextCoeff (P F : K[X]) (σ : K ≃+* K) (a b d l m : K)
    (h : AdditiveEval P)
    (e : P.comp (block p a b) + F.comp (C d * X) = (block p l m).comp (P.map σ.toRingHom))
    (n : ℕ) :
    P.coeff (p^n)*b^(p^n) + P.coeff (p^(n+1))*a^(p^(n+1)) + F.coeff (p^(n+1))*d^(p^(n+1)) =
    l*σ (P.coeff (p^(n+1))) + m*(σ (P.coeff (p^n)))^p := by
  have E := read P F σ a b d l m h e (p^(n+1))
  rw [ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero n)),ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero n)),
    pow_succ,Nat.mul_div_cancel _ hp.out.pos,add_comm] at E
  rw [pow_succ,add_comm]
  simpa only [add_comm] using E
