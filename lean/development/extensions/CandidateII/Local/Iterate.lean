import Core.Printed174

/-!
# Stable extensions for the iterates of the substitution (Article II, Lemma 2.2, `loc:curve`, last sentence)

Printed statement: let `X = x^m`, `k_0 = C(X)` and `f ∈ Ω` with `f ∈ k_0(σf)`. Then `k_0(f) = C(t)` with `X = t^e`,
`σt = ξ t^q`, `ξ^e = 1` and `(e, q) = 1`. If `f ∈ C((X))`, then `f ∈ k_0`. The same conclusions hold for any positive
iterate with its own base.

`iterate w h` is the substitution `σ^h`, with base `q^h`: it is an instance of the structure to which the compiled
Lemma 2.2 applies. `lemma22_iterate` writes the conclusions out for `σ^h`.

Difference: none. The field `C` is algebraically closed and `q` is invertible in it, as in the article (`(q, ℓ) = 1`).
The two memberships at the end of the first part say that `k_0(f) = C(t)`.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open II105 II106 II150 II155 II174

variable {C : Type} [Field C] {q : ℕ}

theorem expand_iterate (hq : 2 ≤ q) (h : ℕ) (y : PowerSeries C) :
    (PowerSeries.expand q (by omega))^[h] y = PowerSeries.expand (q ^ h) (pow_ne_zero h (by omega)) y := by
  induction h generalizing y with
  | zero =>
    ext n
    rw [Function.iterate_zero_apply, PowerSeries.coeff_expand]
    simp
  | succ h ih =>
    rw [Function.iterate_succ_apply, ih]
    ext n
    rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    by_cases d : q ^ h ∣ n
    · obtain ⟨k, rfl⟩ := d
      have p : 0 < q ^ h := pow_pos (by omega) h
      rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ p, PowerSeries.coeff_expand, pow_succ]
      by_cases d' : q ∣ k
      · obtain ⟨c, rfl⟩ := d'
        rw [ite_eq_left (dvd_mul_right _ _), ite_eq_left (Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)),
          Nat.mul_div_cancel_left _ (by omega), ← mul_assoc,
          Nat.mul_div_cancel_left _ (Nat.mul_pos p (by omega))]
      · rw [ite_eq_right d', ite_eq_right fun H => d' (Nat.dvd_of_mul_dvd_mul_left p H)]
    · rw [ite_eq_right d, PowerSeries.coeff_expand, ite_eq_right fun H => d ((pow_succ q h ▸ dvd_mul_right (q ^ h) q).trans H)]

/-- The iterate `σ^h`, as a substitution of base `q^h`. -/
def iterate (w : Setup C q) (h : ℕ) (hh : 0 < h) : Setup C (q ^ h) where
  a :=
    { pos := w.a.pos.trans (Nat.le_self_pow hh.ne' q)
      f := w.a.f ^ h
      acts := fun y => by
        rw [RingHom.coe_pow, ← expand_iterate w.a.pos h y]
        generalize h = n
        induction n generalizing y with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply, w.a.acts, ih, Function.iterate_succ_apply]
      τ := w.a.τ ^ h
      ext := fun x => by
        rw [RingHom.coe_pow]
        generalize h = n
        induction n generalizing x with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ, RingAut.mul_apply, w.a.ext, ih, Function.iterate_succ_apply] }
  σ := w.σ ^ h
  comm := fun z => by
    change inc C ((w.σ ^ h) z) = (w.a.τ ^ h) (inc C z)
    generalize h = n
    induction n generalizing z with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ, RingAut.mul_apply, RingAut.mul_apply, ih, w.comm]

/-- The iterate is `σ^h`, and it acts on `x` by `x ↦ x^{q^h}`. -/
theorem iterate_apply (w : Setup C q) (h : ℕ) (hh : 0 < h) :
    (iterate w h hh).σ = w.σ ^ h ∧ (w.σ ^ h) w.world.x = w.world.x ^ q ^ h :=
  ⟨rfl, (iterate w h hh).world.move⟩

variable [IsAlgClosed C]

/-- **Lemma 2.2 for the positive iterates.** `rho w m hm` is the embedding of `k_0 = C(X)`, `X = x^m`, in `Ω`. If
`f ∈ k_0(σ^h f)`, there is `t` with `X = t^e`, `σ^h t = ξ t^{q^h}`, `ξ^e = 1`, `(e, q^h) = 1` and `k_0(f) = C(t)`; if
moreover `f ∈ C((X))`, then `f ∈ k_0`. -/
theorem lemma22_iterate (w : Setup C q) (unitq : (q : C) ≠ 0) (h : ℕ) (hh : 0 < h) (m : ℕ) (hm : 0 < m)
    (f : O C) (stable : letI := (rho w m hm).toAlgebra
      f ∈ IntermediateField.adjoin (RatFunc C) ({(w.σ ^ h) f} : Set (O C))) :
    (∃ (e : ℕ) (ξ : C) (τ : RatFunc C →+* O C), 0 < e ∧ Nat.Coprime e (q ^ h) ∧ ξ ^ e = 1 ∧
      (∀ c, τ (RatFunc.C c) = w.world.c c) ∧ (τ RatFunc.X) ^ e = w.world.x ^ m ∧
      (w.σ ^ h) (τ RatFunc.X) = w.world.c ξ * (τ RatFunc.X) ^ q ^ h ∧ f ∈ Set.range τ ∧
      (letI := (rho w m hm).toAlgebra
       τ RatFunc.X ∈ IntermediateField.adjoin (RatFunc C) ({f} : Set (O C)))) ∧
    (Laurent.represented w m hm f → ∃ z, rho w m hm z = f) := by
  have u : ((q ^ h : ℕ) : C) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero h unitq
  obtain ⟨st, la⟩ := II174.lemma22 (iterate w h hh) u m hm
  refine ⟨?_, fun hr => la f stable hr⟩
  obtain ⟨e, ξ, τ, he, cop, hc, hX, act, hf, ht⟩ := st f stable
  refine ⟨e, ξ, τ, he, cop, ?_, hc, hX, act, hf, ht⟩
  -- `ξ^e = 1` from the two identities for `t`
  have hX' : (τ RatFunc.X) ^ e = w.world.x ^ m := hX
  have act' : (w.σ ^ h) (τ RatFunc.X) = w.world.c ξ * (τ RatFunc.X) ^ q ^ h := act
  have x0 : w.world.x ≠ 0 := fun h0 => by
    have := w.world.transcendental Polynomial.X (by rw [Polynomial.eval₂_X]; exact h0)
    exact Polynomial.X_ne_zero this
  have E := congrArg (w.σ ^ h) hX'
  rw [map_pow, act', map_pow, (iterate_apply w h hh).2, mul_pow, ← pow_mul, mul_comm (q ^ h) e, pow_mul, hX',
    ← pow_mul, ← pow_mul, mul_comm m (q ^ h)] at E
  have one : w.world.c ξ ^ e = 1 :=
    mul_right_cancel₀ (pow_ne_zero (q ^ h * m) x0) (E.trans (one_mul _).symm)
  rw [← map_pow] at one
  exact w.world.c.injective (one.trans (map_one _).symm)

end CandidateII.Local
