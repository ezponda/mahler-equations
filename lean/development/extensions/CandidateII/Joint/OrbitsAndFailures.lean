import CandidateII.Bridge.LocNonzero
import CandidateII.Joint.MixedWeightsTests
import Core.Dichotomy271
import Core.Failure198
import Core.Join194

/-!
# One-base equations along an orbit, Example 5.4, and constant weights

Three short statements of Section 5 of Article II.

* `no_one_base_equation`: the last sentence of Corollary 5.5 (`core:orbit`). A solution of the system under the
  hypotheses of the Main Theorem satisfies no one-base Mahler equation, for any base `b ≥ 2`, with coefficients in `ℂ[z]`
  and a polynomial inhomogeneous term.
* `separation_fails`, `local_separation_fails`: Example 5.4 (`core:failed-separation`). For `q = 4`, `ℓ = 11`,
  `A = (z-3)(z²-3)`, the comparison in (R1) and the condition (K1) fail for the labels `1` and `2`.
* `constant_weight_class`, `constant_weight_log`: the opening of the section on constant weights. If `Ā_c` is a nonzero
  constant, the class of its divisor is zero, and `f = 0` solves the logarithmic equation of (R2)(b) with `n = 0`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint
open II106

section Orbit
open Polynomial

theorem inc_polynomial_mem (P : ℂ[X]) : II185.inc (P : PowerSeries ℂ) ∈ II185.base := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add, map_add]
    exact II185.base.add_mem hp hq
  | monomial n a =>
    have h : ((monomial n a : ℂ[X]) : PowerSeries ℂ) = PowerSeries.C a * PowerSeries.X ^ n := by
      rw [← C_mul_X_pow_eq_monomial]
      simp
    have e : II185.inc (PowerSeries.C a) = algebraMap ℂ II185.Fr a := by
      rw [PowerSeries.C_eq_algebraMap]
      exact (IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) II185.Fr a).symm
    rw [h, map_mul, map_pow, e]
    exact II185.base.mul_mem (II185.base.algebraMap_mem a)
      (II185.base.pow_mem (IntermediateField.subset_adjoin _ _ rfl) n)

variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l q : ℕ} [hp : Fact l.Prime]
    [NormedAlgebra ℚ_[l] L] {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C]
    [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [Algebra K ℂ]

/-- **Corollary 5.5, last sentence**: a solution `F` satisfies no one-base Mahler equation. If
`P₀ + ∑_{i ≤ d} P_i(z) F(z^(b^i)) = 0` in `ℂ⟦z⟧`, with `b ≥ 2` and `P₀, P_i ∈ ℂ[z]`, all these polynomials are zero.

Uses: OpenAI library (through Theorem A.1).
Difference: a linear equation with an inhomogeneous term is excluded; the text does not say if one is allowed. -/
theorem no_one_base_equation (hq : 2 ≤ q) (c : Nat.Coprime q l) (t : Data l q I G) (test : tests C t)
    (j : K →+* L) (N : I → Set (K × K)) (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (B : Block N) (g : G B.1) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (P₀ : ℂ[X]) (P : Fin (d + 1) → ℂ[X])
    (h : (P₀ : PowerSeries ℂ) + ∑ i : Fin (d + 1), (P i : PowerSeries ℂ) *
      PowerSeries.expand (b ^ i.val) (pow_pos (by omega : 0 < b) i.val).ne' (II266.scalar (F B g)) = 0) :
    P₀ = 0 ∧ ∀ i, P i = 0 := by
  classical
  have ai := (II271.orbit (C := C) t j N F hq c test nodes sol B g b hb).comp
    (fun i : Fin (d + 1) => i.val) Fin.val_injective
  let c₀ : II185.base := ⟨_, inc_polynomial_mem P₀⟩
  let c' : Fin (d + 1) → II185.base := fun i => ⟨_, inc_polynomial_mem (P i)⟩
  let p : MvPolynomial (Fin (d + 1)) II185.base :=
    MvPolynomial.C c₀ + ∑ i, MvPolynomial.C (c' i) * MvPolynomial.X i
  have hp0 : p = 0 := by
    apply algebraicIndependent_iff.mp ai p
    simp only [p, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Function.comp_apply]
    have h1 := congrArg II185.inc h
    rw [map_add, map_sum, map_zero] at h1
    rw [← h1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, II265.atN, dite_eq_left (pow_pos (by omega : 0 < b) i.val)]
    rfl
  have inj {R : ℂ[X]} (hR : II185.inc (R : PowerSeries ℂ) = 0) : R = 0 := by
    have h1 : (R : PowerSeries ℂ) = 0 := (IsFractionRing.injective (PowerSeries ℂ) II185.Fr)
      (hR.trans (map_zero _).symm)
    exact_mod_cast h1
  constructor
  · exact inj (congrArg Subtype.val (linear_zero hp0).1)
  · exact fun i => inj (congrArg Subtype.val ((linear_zero hp0).2 i))

end Orbit

section Separation
open Polynomial II198

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {k : Type} [Field k] [CharP k 11]

theorem weight_eq (i : Unit) : red k (datum.A i) = (X - C 3) * ((X - C 5) * (X - C 6)) := by
  have Z : (11 : k[X]) = 0 := by
    have h : (11 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 11
    have h1 := congrArg (C : k → k[X]) h
    simpa only [map_ofNat, map_zero] using h1
  have h : red k (datum.A i) = (X - 3) * (X ^ 2 - 3) := by simp [datum, II177.exampleData, II177.reduce]
  rw [h]
  simp only [map_ofNat]
  linear_combination ((X - 3) * (X - 3)) * Z

open scoped Classical in
theorem weight_multiplicity (i : Unit) (z : k) : (red k (datum.A i)).rootMultiplicity z =
    (if z = 3 then 1 else 0) + if z ^ 2 = 3 then 1 else 0 := by
  classical
  have Z : (11 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 11
  have ne : (5 : k) ≠ 6 := by
    intro h
    exact one_ne_zero (α := k) (by linear_combination -h)
  have h2 : z ^ 2 = 3 ↔ z = 5 ∨ z = 6 := by
    have h : z ^ 2 - 3 = (z - 5) * (z - 6) := by linear_combination (z - 3) * Z
    rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [weight_eq, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _)
      (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))),
    rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
  congr 1
  by_cases h5 : z = 5
  · have h6 : z ≠ 6 := fun h => ne (h5.symm.trans h)
    rw [ite_eq_left h5, ite_eq_right h6, ite_eq_left (h2.mpr (Or.inl h5))]
  · by_cases h6 : z = 6
    · rw [ite_eq_right h5, ite_eq_left h6, ite_eq_left (h2.mpr (Or.inr h6))]
    · rw [ite_eq_right h5, ite_eq_right h6, ite_eq_right (fun h => (h2.mp h).elim h5 h6)]

/-- **Example 5.4 (`core:failed-separation`)**: the divisors of `Ā` at the labels `2` and `1` differ by an element
of the image of `P_4 - 1`, so the comparison in (R1) fails for these two labels. The labels are not among those
of the Main Theorem, for which the tests hold (`II198.example54`). -/
theorem separation_fails (i : Unit) :
    cob 4 (fun y : kˣ => divA datum i 2 y - 1 * divA datum i 1 y) := by
  classical
  have h3 : (3 : k) ≠ 0 := by
    intro h
    have h1 : ((3 : ℕ) : k) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff k 11] at h1
    exact absurd h1 (by decide)
  let a : kˣ := Units.mk0 3 h3
  have ha (y : kˣ) : (Finsupp.single a (1 : ℚ)) y = if (y : k) = 3 then 1 else 0 := by
    rw [Finsupp.single_apply]
    have h : a = y ↔ (y : k) = 3 := by
      rw [Units.ext_iff, eq_comm]
      rfl
    simp only [h]
  refine ⟨Finsupp.single a 1, fun y => ?_⟩
  rw [ha, ha]
  simp only [divA, weight_multiplicity, Units.val_pow_eq_pow_val, pow_one, ← pow_mul, Nat.reduceMul]
  push_cast
  ring

omit [CharP k 11] in
/-- **Example 5.4**, for (K1): `f = x - 3` satisfies `σf/f = a_2/a_1`, where `a_m = Ā(x^m)`. The condition (K1) would
exclude this for two different sites. -/
theorem local_separation_fails {Ω E : Type} [Field Ω] [Field E] (w : II150.World k Ω E) (hw : w.exponent = 4)
    (i : Unit) : ∃ f : Ω, f ≠ 0 ∧ w.σ f / f = w.c 1 *
      (II150.weightAt w 2 (datum.A i) ^ 1 / II150.weightAt w 1 (datum.A i) ^ 1) := by
  have ev (m : ℕ) : II150.weightAt w m (datum.A i) = (w.x ^ m - w.c 3) * ((w.x ^ m) ^ 2 - w.c 3) := by
    have h : red k (datum.A i) = (X - C 3) * (X ^ 2 - C 3) := by
      simp [datum, II177.exampleData, II177.reduce, map_ofNat]
    rw [II150.weightAt, h]
    simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_pow]
  have ne (P : k[X]) (hP : P ≠ 0) : P.eval₂ w.c w.x ≠ 0 := fun h => hP (w.transcendental P h)
  have h1 : w.x - w.c 3 ≠ 0 := by
    have h := ne (X - C 3) (X_sub_C_ne_zero _)
    simpa only [eval₂_sub, eval₂_X, eval₂_C] using h
  have h2 : w.x ^ 2 - w.c 3 ≠ 0 := by
    have h := ne (X ^ 2 - C 3) (X_pow_sub_C_ne_zero (by decide) _)
    simpa only [eval₂_sub, eval₂_X, eval₂_C, eval₂_pow] using h
  refine ⟨w.x - w.c 3, h1, ?_⟩
  rw [map_sub, w.move, w.fix, hw, ev, ev, map_one, one_mul, pow_one, pow_one, pow_one,
    div_eq_div_iff h1 (mul_ne_zero h1 h2)]
  ring

end Separation

section ConstantWeight
variable {C : Type} [Field C] {l q : ℕ} {I : Type} {G : I → Type}

/-- If `Ā_c` is constant, its divisor on `C^×` is zero, so the nonvanishing clause of (R1) fails at every site. -/
theorem constant_weight_class [Fact l.Prime] (t : Data l q I G) (i : I) (a : C)
    (h : red C (t.A i) = Polynomial.C a) (m : ℕ) : cob q (divA t i m : Cˣ → ℚ) := by
  refine ⟨0, fun y => ?_⟩
  simp [divA, h, Polynomial.rootMultiplicity_C]

/-- If `Ā_c` is constant, `f = 0` solves the logarithmic equation with `n = 0`, so (R2)(b) fails. -/
theorem constant_weight_log [hp : Fact l.Prime] (hq : 0 < q) (t : Data l q I G) (i : I) (a : C)
    (h : red C (t.A i) = Polynomial.C a) : ¬ Bridge.LogTest C t i := by
  intro H
  refine H ⟨0, hp.out.pos⟩ ⟨0, ?_⟩
  have z : sig q (0 : RatFunc C) = 0 := by rw [II254.sig hq, map_zero]
  simp [z, h, rf]

end ConstantWeight
end CandidateII.Joint
