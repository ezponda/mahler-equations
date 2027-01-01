import Core.Return170
import Mathlib.Algebra.Polynomial.Expand
noncomputable section
namespace II174
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
theorem normStep (α : K →+* K) (σ : L ≃+* L)
    (comm : ∀ t, σ (algebraMap K L t) = algebraMap K L (α t))
    (x : L) (hx : IsIntegral K x) (xn : x ≠ 0) (r : K) (rn : r ≠ 0)
    (e : σ x = algebraMap K L r * x) :
    ∃ (z : K) (n : ℕ), z ≠ 0 ∧ 0 < n ∧ α z = r^n * z := by
  let P := minpoly K x
  let Q := (P.map α).comp (C r * X)
  have mon : P.Monic := minpoly.monic hx
  have E : (algebraMap K L).comp α = σ.toRingHom.comp (algebraMap K L) :=
    RingHom.ext fun t => (comm t).symm
  have dv : P ∣ Q := by
    apply minpoly.dvd
    rw [aeval_def,show Q = _ from rfl,eval₂_comp,eval₂_mul,eval₂_C,eval₂_X,← e,eval₂_map,E]
    change eval₂ _ (σ.toRingHom x) P = _
    rw [← hom_eval₂,← aeval_def,show aeval x P = 0 from minpoly.aeval _ _,map_zero]
  have deg : Q.natDegree ≤ P.natDegree := by
    rw [show Q = _ from rfl,natDegree_comp,natDegree_C_mul_X _ rn,mul_one]
    exact natDegree_map_le
  have lc : Q.leadingCoeff = r^P.natDegree := by
    rw [show Q = _ from rfl,leadingCoeff_comp (by rw [natDegree_C_mul_X _ rn]; simp),
      leadingCoeff_C_mul_X,(mon.map α).leadingCoeff,one_mul,natDegree_map_eq_of_injective α.injective]
  have H := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le mon dv deg
  rw [lc] at H
  refine ⟨P.coeff 0,P.natDegree,minpoly.coeff_zero_ne_zero hx xn,minpoly.natDegree_pos hx,?_⟩
  have eq := congrArg (eval (0 : K)) H
  simpa only [Q,eval_comp,eval_mul,eval_C,eval_X,mul_zero,← coeff_zero_eq_eval_zero,
    coeff_map] using eq

open II106 II150 II155
variable {k : Type} [Field k] {q : ℕ}

def embed (k : Type) [Field k] := algebraMap (Polynomial k) (RatFunc k)

theorem embInj : Function.Injective (embed k) := IsFractionRing.injective _ _

theorem expInj (hq : 0 < q) :
    Function.Injective ((embed k).comp (expand k q).toRingHom) := by
  refine embInj.comp ?_
  intro a b e
  apply sub_eq_zero.mp
  by_contra hn
  exact (expand_ne_zero hq |>.mpr hn) (by rw [map_sub]; exact sub_eq_zero.mpr e)

def sub (k : Type) [Field k] (hq : 0 < q) : RatFunc k →+* RatFunc k :=
  IsFractionRing.lift (expInj hq)

theorem sub_emb (hq : 0 < q) (P : Polynomial k) :
    sub k hq (embed k P) = embed k (expand k q P) := by
  exact IsFractionRing.lift_algebraMap (expInj hq) P

theorem lift_emb (P : Polynomial k) :
    i k (embed k P) = P.eval₂ (con k) (arg k) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,eval₂_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [embed,con,arg,eval₂_mul]

theorem sub_comm (w : Setup k q) (hq : 0 < q) (z : RatFunc k) :
    w.σ (i k z) = i k (sub k hq z) := by
  have e (P : Polynomial k) : w.σ (i k (embed k P)) = i k (sub k hq (embed k P)) := by
    rw [sub_emb,lift_emb,lift_emb,expand_eq_comp_X_pow,eval₂_comp,eval₂_pow,eval₂_X]
    have H : w.σ.toRingHom.comp (con k) = con k := RingHom.ext w.world.fix
    change w.σ.toRingHom _ = _
    rw [hom_eval₂,H]
    exact congrArg (fun x => P.eval₂ (con k) x) w.world.move
  have hz : embed k z.num / embed k z.denom = z := RatFunc.num_div_denom z
  rw [← hz,map_div₀,map_div₀,e,e,map_div₀,map_div₀]
