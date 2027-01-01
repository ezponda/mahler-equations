import Exact.TwistCost

/-! A short polynomial row test for the rational increments excludes
a zero cross product, even with coefficients in the slow functions. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical
variable {Y I : Type} [Fintype I] [Fintype Y] {y : Y → Series} {x : I → Series}
variable {h H d e p : ℕ} {a D : Series} {P : GermPoly I} {g : Rot p}

omit [Fintype Y] in
theorem affineForm (der : ∀ i, pderiv i P = C ((pderiv i P).coeff 0)) :
    P = C (P.coeff 0) + ∑ i, C ((pderiv i P).coeff 0) * X i := by
  let L : GermPoly I := ∑ i, C ((pderiv i P).coeff 0)*X i
  have t (i : I) : pderiv i L = C ((pderiv i P).coeff 0) := by
    unfold L
    rw [map_sum,sum_eq_single i]
    · rw [pderiv_C_mul,pderiv_X_self,mul_one]
    · intro j _ ne;rw [pderiv_C_mul,pderiv_X_of_ne ne,mul_zero]
    · simp
  have e : P-L = C ((P-L).coeff 0) :=
    zeroPartials fun i => by rw [map_sub,der i,t,sub_self]
  have z : mvCoeff 0 L = 0 := by simp [L,coeff_sum,coeff_C_mul,coeff_X]
  rw [coeff_sub,z,sub_zero] at e
  exact sub_eq_iff_eq_add.mp e

omit [Fintype Y] in
theorem affineTwist (g : Rot p) (x : I → Series)
    (der : ∀ i, pderiv i P = C ((pderiv i P).coeff 0)) :
    mvCoeff 0 (twist g x P) = rotate g (mvCoeff 0 P) +
      ∑ i, rotate g ((pderiv i P).coeff 0) * increment (x i) g := by
  conv => lhs;rw [affineForm der]
  simp only [map_add,twistC,map_sum,map_mul,twistX,← constantCoeff_eq,
    constantCoeff_C,constantCoeff_X,zero_add,increment]

theorem invariantConstant (hp : p.Prime) (fy : ∀ j, y j ∈ fixedMod p)
    (li : LinearIndependent K (cl ∘ y)) (fx : ∀ i, x i ∈ fixedMod p)
    (slow : clearsAt g y H D) (test : rowTestZ (h+(h+H*e)) (fun i => increment (x i) g))
    (nz : a ≠ 0) (pa : a ∈ slowSpace y h e) (pr : priced y h e P) (bd : limited d P)
    (eq : C a * twist g x P = C (rotate g a) * P) : P = C (P.coeff 0) := by
  induction d generalizing P with
  | zero => exact limitedConstant bd
  | succ d ih =>
    have der (i : I) : pderiv i P = C ((pderiv i P).coeff 0) := by
      apply ih (pricedDeriv pr i) (limitedDeriv bd i)
      have v := congrArg (pderiv i) eq
      rwa [pderiv_C_mul,pderiv_C_mul,twistDeriv] at v
    let A (i : I) := a * (D^e * rotate g ((pderiv i P).coeff 0))
    let B := mvCoeff 0 P * (D^e * rotate g a) - a * (D^e * rotate g (mvCoeff 0 P))
    have v := congrArg (fun Q => AddMonoidAlgebra.coeff Q 0) eq
    rw [coeff_C_mul,coeff_C_mul,affineTwist g x der] at v
    have row : ∑ i, A i * increment (x i) g = B := by
      have t := congrArg (D^e * ·) v
      calc
        _ = a * (D^e * ∑ i, rotate g ((pderiv i P).coeff 0) * increment (x i) g) := by
          rw [Finset.mul_sum,Finset.mul_sum]
          exact sum_congr rfl fun i _ => by unfold A;ring
        _ = B := by unfold B;linear_combination t
    have small : ∀ i, A i ∈ slowSpace y (h+(h+H*e)) (e+e) :=
      fun i => slowMul pa (rotateSlow g slow (pricedDeriv pr i 0))
    have b : B ∈ slowSpace y (h+(h+H*e)) (e+e) :=
      Submodule.sub_mem _ (slowMul (pr 0) (rotateSlow g slow pa))
        (slowMul pa (rotateSlow g slow (pr 0)))
    have z := slowRow hp fy li (fun i => fx i g) test A B small b row
    apply zeroPartials
    intro i
    have q := (mul_eq_zero.mp ((mul_eq_zero.mp (z i)).resolve_left nz)).resolve_left
      (pow_ne_zero _ slow.1)
    have r := congrArg (rotate g⁻¹) q
    rw [← rotateMul, inv_mul_cancel, rotateOne, (rotate g⁻¹).map_zero] at r
    rw [der i,r,map_zero]

theorem crossNonzero (hp : p.Prime) (fy : ∀ j, y j ∈ fixedMod p)
    (li : LinearIndependent K (cl ∘ y)) (fx : ∀ i, x i ∈ fixedMod p)
    (slow : clearsAt g y H D) (test : rowTestZ (h+(h+H*e)) (fun i => increment (x i) g))
    (pr : priced y h e P) (bd : limited (d+1) P) {m : I →₀ ℕ} (hm : m ∈ topSet (d+1) P) :
    crossTwist g x P m ≠ 0 := by
  intro z
  obtain ⟨mem,t⟩ := mem_filter.mp hm
  have ne : m ≠ 0 := by intro h;simp [h] at t
  have nz := mem_support_iff.mp mem
  have a := invariantConstant hp fy li fx slow test nz (pr m) pr bd (sub_eq_zero.mp z)
  apply nz
  conv => lhs; rw [a]
  rw [coeff_C,if_neg (Ne.symm ne)]
end ArticleI
