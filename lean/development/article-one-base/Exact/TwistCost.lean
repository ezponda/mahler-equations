import Exact.ClearedRotation

/-! Estimates for the rotated coefficients, including the cost of
clearing the fast increments after the test for nonvanishing. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical
variable {Y I : Type} [Fintype I] [Fintype Y] {y : Y → Series} {x : I → Series}
variable {h H b d e p : ℕ} {D E : Series} {P : GermPoly I} {g : Rot p}

theorem twistConstantCost (a : priced y h e P) (bd : limited d P)
    (slow : clearsAt g y H D) (fast : clearsAt g x b E) :
    (D^e * E^d) * mvCoeff 0 (twist g x P) ∈ slowSpace y ((h+H*e)+b*d) e := by
  rw [twistZero,P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Submodule.sum_mem
  intro m hm
  have t : m.degree ≤ d := le_of_not_gt (fun z => mem_support_iff.mp hm (bd m z))
  have cp := clearProduct (fun i => increment (x i) g) (shortSlow fast.2.1 y)
    (fun i => shortSlow (fast.2.2 i) y) m t
  rw [zero_mul] at cp
  have s := slowMul (rotateSlow g slow (a m)) cp
  rw [Nat.add_zero] at s
  rw [map_monomial,eval_monomial,Finsupp.prod_fintype _ _ (by simp),mul_mul_mul_comm]
  exact s

theorem twistCost (a : priced y h e P) (bd : limited d P)
    (slow : clearsAt g y H D) (fast : clearsAt g x b E) (m : I →₀ ℕ) :
    (D^e * E^d) * mvCoeff m (twist g x P) ∈ slowSpace y ((h+H*e)+b*d) e := by
  suffices ∀ n : ℕ, ∀ u : I →₀ ℕ, u.degree = n → ∀ Q : GermPoly I, priced y h e Q →
      limited d Q → (D^e * E^d) * mvCoeff u (twist g x Q) ∈ slowSpace y ((h+H*e)+b*d) e from
    this _ _ rfl P a bd
  intro n
  induction n with
  | zero =>
    intro u hu Q q t
    have z : u = 0 := by
      by_contra v
      obtain ⟨i,r,rfl⟩ := splitExponent v
      simp only [map_add,Finsupp.degree_single] at hu
      omega
    rw [z]
    exact twistConstantCost q t slow fast
  | succ n ih =>
    intro u hu Q q t
    obtain ⟨i,r,rfl⟩ := splitExponent (show u ≠ 0 by intro z;simp [z] at hu)
    rw [map_add,Finsupp.degree_single] at hu
    have t' : limited d (pderiv i Q) := limitedDeriv (d:=d)
      (fun j hj => t j (by omega)) i
    have s := ih r (by omega) _ (pricedDeriv q i) t'
    rw [← twistDeriv,coeff_pderiv,← mul_assoc,← Nat.cast_succ,mul_comm _ (↑(r i+1) : Series),
      ← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul K] at s
    have nz : ((r i+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa only [inv_smul_smul₀ nz] using
      (slowSpace y ((h+H*e)+b*d) e).smul_mem (((r i+1:ℕ):K)⁻¹) s

theorem crossCost (a : priced y h e P) (bd : limited d P)
    (slow : clearsAt g y H D) (fast : clearsAt g x b E) (m : I →₀ ℕ) :
    priced y (h+((h+H*e)+b*d)) (e+e) (C (D^e * E^d) * crossTwist g x P m) := by
  intro r
  rw [coeff_C_mul,crossTwist,coeff_sub,coeff_C_mul,coeff_C_mul,mul_sub,
    mul_left_comm (D^e * E^d) (mvCoeff m P),mul_comm (rotate g _) (mvCoeff r P),
    mul_left_comm (D^e * E^d) (mvCoeff r P)]
  apply Submodule.sub_mem
  · exact slowMul (a m) (twistCost a bd slow fast r)
  apply slowMul (a r)
  have f := slowPow (shortSlow fast.2.1 y) d
  rw [zero_mul] at f
  have t := slowMul (rotateSlow g slow (a m)) f
  rwa [Nat.add_zero,mul_right_comm] at t

omit [Fintype I] [Fintype Y] in
theorem clearLimited (t : limited d P) (u : Series) : limited d (C u * P) := by
  intro m hm
  rw [coeff_C_mul,t _ hm,mul_zero]

omit [Fintype I] [Fintype Y] in
theorem clearTop (d : ℕ) (u : Series) (Q : GermPoly I) :
    topSet d (C u * Q) ⊆ topSet d Q := by
  intro m hm
  obtain ⟨ne,e⟩ := mem_filter.mp hm
  have z := mem_support_iff.mp ne
  rw [coeff_C_mul] at z
  exact mem_filter.mpr ⟨mem_support_iff.mpr (right_ne_zero_of_mul z),e⟩
end ArticleI
