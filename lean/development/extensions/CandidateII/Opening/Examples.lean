import Mathlib
import Core.Euler

/-!
# One-line examples of Article II

* `contracted_line`: Appendix A, comparison of Hilbert functions: `(a, b) ↦ (a, ab)` contracts the line `a = 0`.
* `etale_not_birational`: Appendix A, introduction: `Y ↦ Y + Y³` in characteristic three.
* `cube_determinant`: Appendix A, the local determinant: `P(Y) = Y³` at zero in characteristic three.
* `euler_congruence`: Section 3, after Proposition 3.5 (`norm:fiber`): `θ` and `θ^ℓ` agree modulo `ℓ` on integral series.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Opening
open Polynomial
open II105 (theta coeff_theta coeff_theta_iterate)

/-- **Article II, Appendix A (`mult`), proof of the comparison of degrees**: "On fibre coordinates `a, b`, the map
`(a, b) ↦ (a, ab)`, which contracts the line `a = 0`, shows that generic finiteness alone would not suffice." Over every point
with `a ≠ 0` there is exactly one point, and the whole line `a = 0`, which is infinite, goes to `(0, 0)`. Uses: none.
Difference: the drop of the dimension is expressed by the image of the line being one point. -/
theorem contracted_line (C : Type*) [Field C] [Infinite C] :
    let w : C × C → C × C := fun p => (p.1, p.1 * p.2)
    (∀ q : C × C, q.1 ≠ 0 → ∃! p, w p = q) ∧
    {p : C × C | p.1 = 0}.Infinite ∧ w '' {p : C × C | p.1 = 0} = {(0, 0)} := by
  intro w
  refine ⟨fun q hq => ⟨(q.1, q.2 / q.1), ?_, ?_⟩, ?_, ?_⟩
  · exact Prod.ext rfl (mul_div_cancel₀ _ hq)
  · intro p hp
    replace hp : (p.1, p.1 * p.2) = q := hp
    have h1 : p.1 = q.1 := (Prod.ext_iff.mp hp).1
    have h2 : p.1 * p.2 = q.2 := (Prod.ext_iff.mp hp).2
    refine Prod.ext h1 ?_
    change p.2 = q.2 / q.1
    rw [eq_div_iff hq, ← h2, h1, mul_comm]
  · refine (Set.infinite_range_of_injective (f := fun b : C => ((0 : C), b)) fun x y h =>
      congrArg Prod.snd h).mono ?_
    rintro _ ⟨b, rfl⟩
    rfl
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h : p.1 = 0 := hp
      exact Prod.ext h (show p.1 * p.2 = 0 by rw [h, zero_mul])
    · rintro rfl
      exact ⟨(0, 0), rfl, Prod.ext rfl (mul_zero _)⟩

/-- **Article II, Appendix A (`mult`), introduction**: "Such a map need not be birational, … This can occur even for étale maps such
as `Y ↦ Y + Y³` in characteristic three, which has the form `Y ↦ aY + bY^ℓ`." The map is finite, its derivative is `1`, and `Y` is
not a rational function `A/B` of `Y + Y³`. Uses: none. Difference: "étale" is stated as: the derivative is the constant `1`. -/
theorem etale_not_birational (k : Type*) [Field k] [CharP k 3] :
    let φ : k[X] := X + X ^ 3
    derivative φ = 1 ∧ (compRingHom φ).Finite ∧ ∀ A B : k[X], B ≠ 0 → A.comp φ ≠ X * B.comp φ := by
  intro φ
  have three : ((3 : ℕ) : k) = 0 := CharP.cast_eq_zero k 3
  have deg : φ.natDegree = 3 := by
    have h : φ = C 1 * X ^ 3 + C 0 * X ^ 2 + C 1 * X + C 0 := by
      simp only [φ, map_one, map_zero]
      ring
    rw [h]
    exact natDegree_cubic one_ne_zero
  refine ⟨?_, ?_, fun A B hB h => ?_⟩
  · change derivative (X + X ^ 3 : k[X]) = 1
    rw [derivative_add, derivative_X, derivative_X_pow, three, C_0, zero_mul, add_zero]
  · have const (c : k) : (compRingHom φ).IsIntegralElem (Polynomial.C c) := by
      have h := (compRingHom φ).isIntegralElem_map (x := Polynomial.C c)
      rwa [coe_compRingHom_apply, C_comp] at h
    have var : (compRingHom φ).IsIntegralElem (X : k[X]) := by
      refine ⟨X ^ 3 + X - Polynomial.C X, by monicity!, ?_⟩
      rw [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, coe_compRingHom_apply, X_comp]
      simp only [φ]
      ring
    have int : (compRingHom φ).IsIntegral := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial]
        refine RingHom.IsIntegralElem.mul _ (const c) ?_
        induction n with
        | zero =>
          rw [pow_zero]
          exact RingHom.isIntegralElem_one _
        | succ n ih =>
          rw [pow_succ]
          exact RingHom.IsIntegralElem.mul _ ih var
    refine int.to_finite (RingHom.FiniteType.of_comp_finiteType (f := (Polynomial.C : k →+* k[X])) ?_)
    have e : (compRingHom φ).comp (Polynomial.C : k →+* k[X]) = Polynomial.C :=
      RingHom.ext fun c => by rw [RingHom.comp_apply, coe_compRingHom_apply, C_comp]
    rw [e]
    have h := RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k k[X])
    rwa [Polynomial.algebraMap_eq] at h
  · have Bc : B.comp φ ≠ 0 := by
      intro z
      rcases comp_eq_zero_iff.mp z with h0 | ⟨-, h0⟩
      · exact hB h0
      · rw [h0, natDegree_C] at deg
        exact absurd deg (by norm_num)
    have d := congrArg natDegree h
    rw [natDegree_mul X_ne_zero Bc, natDegree_comp, natDegree_comp, natDegree_X, deg] at d
    omega

/-- The ideal of the point `0` of the line. -/
def originIdeal (F : Type*) [Field F] : Ideal F[X] := Ideal.span {X}

instance (F : Type*) [Field F] : (originIdeal F).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

/-- **Article II, Appendix A (`mult`), "The local determinant"**: "For `P(Y) = Y³` at zero in characteristic three the determinant
class is `Y²` modulo `Y³`, although the Jacobian vanishes." Here `r = 1`; `M(Z, Y)` is the polynomial with
`P(Z) - P(Y) = M(Z, Y)(Z - Y)` (`Z` is the outer variable), so the determinant at the selected point `a = 0` is `M(0, Y)`; `R` is the
local ring `F[Y]_{(Y)}`. The class is not zero in `R/(P)`, and `dP/dY = 0`. Uses: none. Difference: none. -/
theorem cube_determinant {F : Type*} [Field F] [CharP F 3] :
    (∃! M : F[X][X], X ^ 3 - C (X ^ 3) = M * (X - C X)) ∧
    (∀ M : F[X][X], X ^ 3 - C (X ^ 3) = M * (X - C X) → M.eval 0 = X ^ 2) ∧
    (∀ (R : Type*) [CommRing R] [Algebra F[X] R] [IsLocalization.AtPrime R (originIdeal F)],
      algebraMap F[X] R (X ^ 2) ∉ Ideal.span {algebraMap F[X] R (X ^ 3)}) ∧
    derivative (X ^ 3 : F[X]) = 0 := by
  have three : ((3 : ℕ) : F) = 0 := CharP.cast_eq_zero F 3
  refine ⟨⟨X ^ 2 + X * C X + C X ^ 2, ?_, fun M hM => ?_⟩, fun M hM => ?_, fun R _ _ _ h => ?_, ?_⟩
  · simp only [C_pow]
    ring
  · refine mul_right_cancel₀ (X_sub_C_ne_zero (X : F[X])) (hM.symm.trans ?_)
    simp only [C_pow]
    ring
  · have h := congrArg (eval 0) hM
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul] at h
    refine mul_right_cancel₀ (X_ne_zero (R := F)) ?_
    linear_combination h
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp h
    obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq (originIdeal F).primeCompl r
    have inj : Function.Injective (algebraMap F[X] R) :=
      IsLocalization.injective R (originIdeal F).primeCompl_le_nonZeroDivisors
    have e : algebraMap F[X] R (X ^ 2 * (s : F[X])) = algebraMap F[X] R (X ^ 3 * p) := by
      rw [map_mul, hr, mul_assoc, IsLocalization.mk'_spec, ← map_mul]
    have e' := inj e
    have t : (s : F[X]) = X * p := by
      refine mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := F))) (e'.trans ?_)
      ring
    exact s.2 (by rw [t]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  · rw [derivative_X_pow, three, C_0, zero_mul]

/-- **Article II, Section 3, after Proposition 3.5 (`norm:fiber`)**: "orders one and `ℓ`
already agree coefficientwise modulo `ℓ` on integral series". `θ = z d/dz`. For every commutative ring `R`, `f ∈ R[[z]]` and every prime `ℓ`, the
coefficients of `θ^ℓ f - θ f` are multiples of `ℓ`, so `θ^ℓ f` and `θ f` have the same reduction modulo `ℓ`, and the same reduced
values. Uses: none. Difference: none. -/
theorem euler_congruence {R : Type*} [CommRing R] (l : ℕ) [Fact l.Prime] (f : PowerSeries R) :
    (∀ n, (l : R) ∣ PowerSeries.coeff n (theta^[l] f) - PowerSeries.coeff n (theta f)) ∧
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(l : R)})) (theta^[l] f) =
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(l : R)})) (theta f) := by
  have dvd (n : ℕ) : (l : R) ∣ PowerSeries.coeff n (theta^[l] f) - PowerSeries.coeff n (theta f) := by
    have h : (l : ℤ) ∣ (n : ℤ) ^ l - n := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp ?_
      push_cast
      rw [ZMod.pow_card, sub_self]
    obtain ⟨m, hm⟩ := h
    have e := congrArg (Int.cast : ℤ → R) hm
    push_cast at e
    refine ⟨m * PowerSeries.coeff n f, ?_⟩
    rw [coeff_theta_iterate, coeff_theta]
    linear_combination PowerSeries.coeff n f * e
  refine ⟨dvd, PowerSeries.ext fun n => ?_⟩
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton.mpr (dvd n)

end CandidateII.Opening
end
