import Mathlib

/-!
# Elementary part of Corollary `movedpoints` of Article I-R9

The printed proof of Corollary `movedpoints` (points moved by a local
automorphism) has three ingredients:

1. Lemma `rotdiff` and Theorem A(1): for a root of unity `η ≠ 1` of prime
   power order, `f(ηγ) - f(γ)` is transcendental;
2. continuity: if `σ` is a continuous automorphism with `σ(β) = ξβ` and `f`
   has rational coefficients, then `σ(f(β)) = f(ξβ)`; and `σ` maps algebraic
   numbers to algebraic numbers;
3. for part (2), automorphisms of `ℂ₂` moving prescribed roots of unity
   (local class field theory of `ℚ₂(μ_n)`).

This file proves ingredient 2 and the deduction "1 and 2 imply that `f(β)` is
transcendental", for an arbitrary topological field, together with the complex
case of part (3) (`σ` = complex conjugation). Ingredient 1 is in
`CandidateI.RotDiff` (Lemma `rotdiff`(1)) and `CandidateI.Moved` (the step
through Theorem A(1), assuming that `f(ηz) - f(z)` is not rational, which is
Lemma `rotdiff`(2) and is not formalized). Ingredient 3 is not formalized: it
needs the extension of automorphisms of finite extensions of `ℚ₂` to
continuous automorphisms of `ℂ₂` and the Galois groups of `ℚ₂(μ_n)`, which
Mathlib does not provide.
-/

set_option autoImplicit false

namespace CandidateI.Torsion

/-- A continuous ring homomorphism carries the sum of a power series with
rational coefficients at `β` to its sum at `σ β`. -/
theorem hasSum_map {F F' : Type*} [Field F] [Field F'] [TopologicalSpace F]
    [TopologicalSpace F'] [CharZero F] [CharZero F'] (σ : F →+* F') (hσ : Continuous σ)
    (a : ℕ → ℚ) {β y : F} (h : HasSum (fun n => (a n : F) * β ^ n) y) :
    HasSum (fun n => (a n : F') * σ β ^ n) (σ y) := by
  have := h.map σ hσ
  simpa only [Function.comp_def, map_mul, map_pow, map_ratCast] using this

/-- If `σ β = ξ β` and the series converges at `β` and at `ξβ`, then
`σ(f(β)) = f(ξβ)`. -/
theorem map_value {F : Type*} [Field F] [TopologicalSpace F] [T2Space F] [CharZero F]
    (σ : F →+* F) (hσ : Continuous σ) (a : ℕ → ℚ) {β ξ y y' : F} (hβ : σ β = ξ * β)
    (h : HasSum (fun n => (a n : F) * β ^ n) y)
    (h' : HasSum (fun n => (a n : F) * (ξ * β) ^ n) y') : σ y = y' := by
  have := hasSum_map σ hσ a h
  rw [hβ] at this
  exact this.unique h'

/-- The deduction of Corollary `movedpoints`(1) from its two ingredients: if a
ring endomorphism maps `f(β)` to `f(ξβ)` and `f(ξβ) - f(β)` is transcendental
over `ℚ`, then `f(β)` is transcendental over `ℚ`. -/
theorem transcendental_of_moved {F : Type*} [Field F] [CharZero F] (σ : F →+* F) {y y' : F}
    (hy : σ y = y') (hd : Transcendental ℚ (y' - y)) : Transcendental ℚ y := by
  intro alg
  apply hd
  have alg' : IsAlgebraic ℚ y' := by
    rw [← hy]
    exact alg.algHom σ.toRatAlgHom
  exact (alg'.isIntegral.sub alg.isIntegral).isAlgebraic

/-- Corollary `movedpoints`, the deduction of (1): a continuous automorphism
with `σ(β) = ξβ` and the transcendence of `f(ξβ) - f(β)` give the
transcendence of `f(β)`. -/
theorem transcendental_value {F : Type*} [Field F] [TopologicalSpace F] [T2Space F]
    [CharZero F] (σ : F →+* F) (hσ : Continuous σ) (a : ℕ → ℚ) {β ξ y y' : F}
    (hβ : σ β = ξ * β) (h : HasSum (fun n => (a n : F) * β ^ n) y)
    (h' : HasSum (fun n => (a n : F) * (ξ * β) ^ n) y')
    (hd : Transcendental ℚ (y' - y)) : Transcendental ℚ y :=
  transcendental_of_moved σ (map_value σ hσ a hβ h h') hd

/-- Corollary `movedpoints`(3), the deduction in the complex embedding:
complex conjugation moves `β` to `(conj β / β) β`. -/
theorem transcendental_complex (a : ℕ → ℚ) {β y y' : ℂ} (hβ : β ≠ 0)
    (h : HasSum (fun n => (a n : ℂ) * β ^ n) y)
    (h' : HasSum (fun n => (a n : ℂ) * ((starRingEnd ℂ β / β) * β) ^ n) y')
    (hd : Transcendental ℚ (y' - y)) : Transcendental ℚ y :=
  transcendental_value (starRingEnd ℂ) Complex.continuous_conj a
    (by rw [div_mul_cancel₀ _ hβ]) h h' hd

/-- For purely imaginary `β`, complex conjugation acts as `β ↦ -β`. -/
theorem conj_of_re_zero {β : ℂ} (h : β.re = 0) : starRingEnd ℂ β = -1 * β := by
  apply Complex.ext <;> simp [h]

end CandidateI.Torsion
