import CandidateII.Joint.LongDefs
import Core.Degree218
import Core.Free175
import Core.Cycle175
import Core.LevelPole175
import Core.Return175

/-!
# Example 5.14: an obstruction in the third equation

Article II, Example 5.14 (`ext:third-test`). `ℓ = 2`, `q = 3`, one index, one input `Θ_{0,1} = X/(1-X)`, and
`A = B = 1 + X + X³`, `U = X + X² + X³`, `D = A (σU - U)`, with integer coefficients.

* `pair_soluble`: the pair of (R2)(a) has the solution `u_0 = U`, `u_1 = V = 1 + X² + X³ + X⁴ + X⁶`, so the Main
  Theorem does not apply (`main_theorem_tests_fail`).
* `third_equation`: the system (`ext:chain-test`) has no solution for `h = 2`.
* `third_equation_tests`: all the hypotheses of Corollary 5.13 hold for these data.

The reductions are over any algebraically closed field of characteristic two.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Long.ThirdEquation
open Polynomial II106 II174 II175 II177

local instance primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Polynomials
variable (k : Type) [Field k]

/-- `A = B = 1 + X + X³`. -/
def shortWeight : k[X] := 1 + X + X ^ 3
/-- `U = X + X² + X³`, the solution of the first equation. -/
def firstSolution : k[X] := X + X ^ 2 + X ^ 3
/-- `V = 1 + X² + X³ + X⁴ + X⁶`, the solution of the second equation. -/
def secondSolution : k[X] := 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6
/-- The right side of the third equation; its exponents are `1, 2, 3, 9, 12, 18, 24, 36`. -/
def thirdSide : k[X] := X ^ 1 + X ^ 2 + X ^ 3 + X ^ 9 + X ^ 12 + X ^ 18 + X ^ 24 + X ^ 36

variable {k}

theorem shortWeight_natDegree : (shortWeight k).natDegree = 3 := by
  unfold shortWeight
  compute_degree!

theorem shortWeight_ne_zero : shortWeight k ≠ 0 := by
  intro h
  have h1 := shortWeight_natDegree (k := k)
  rw [h, natDegree_zero] at h1
  omega

theorem thirdSide_natDegree : (thirdSide k).natDegree = 36 := by
  unfold thirdSide
  compute_degree!

/-- For `F ≠ 0` with `2 deg F ≠ deg M`, the degrees `3 deg F` and `deg M + deg F` are distinct, and the greater
one is the degree of `F(X³) - M F`. -/
theorem natDegree_shift {F M : k[X]} (hF : F ≠ 0) (hM : M ≠ 0) (h : 2 * F.natDegree ≠ M.natDegree) :
    (F.comp (X ^ 3) - M * F).natDegree = max (3 * F.natDegree) (M.natDegree + F.natDegree) := by
  have h1 : (F.comp (X ^ 3)).natDegree = 3 * F.natDegree := by
    rw [natDegree_comp, natDegree_X_pow, mul_comm]
  have h2 : (M * F).natDegree = M.natDegree + F.natDegree := natDegree_mul hM hF
  rcases lt_or_gt_of_ne (show 3 * F.natDegree ≠ M.natDegree + F.natDegree by omega) with h3 | h3
  · rw [natDegree_sub_eq_right_of_natDegree_lt (by omega), h2, max_eq_right h3.le]
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), h1, max_eq_left h3.le]

variable [CharP k 2]

theorem two_eq_zero : (2 : k[X]) = 0 := by
  have h : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  have h1 := congrArg (C : k → k[X]) h
  simpa only [map_ofNat, map_zero] using h1

/-- `σV - A V = U - (σU)²`. -/
theorem second_equation : (secondSolution k).comp (X ^ 3) - shortWeight k * secondSolution k =
    firstSolution k - ((firstSolution k).comp (X ^ 3)) ^ 2 := by
  simp only [secondSolution, shortWeight, firstSolution, add_comp, one_comp, X_comp, X_pow_comp]
  linear_combination ((-1) * X ^ 1 + (-1) * X ^ 2 + (-2) * X ^ 3 + (-1) * X ^ 4 + (-1) * X ^ 5 +
    (-1) * X ^ 7 + X ^ 9 + 2 * X ^ 12 + X ^ 15 + X ^ 18) * two_eq_zero (k := k)

/-- `A V - (σV)²` in characteristic two. -/
theorem third_side : shortWeight k * secondSolution k - ((secondSolution k).comp (X ^ 3)) ^ 2 =
    thirdSide k := by
  simp only [secondSolution, shortWeight, thirdSide, add_comp, one_comp, X_pow_comp]
  linear_combination (X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + (-1) * X ^ 9 + (-2) * X ^ 12 + (-1) * X ^ 15 +
    (-3) * X ^ 18 + (-1) * X ^ 21 + (-2) * X ^ 24 + (-1) * X ^ 27 + (-1) * X ^ 30 +
    (-1) * X ^ 36) * two_eq_zero (k := k)

/-- `A³` in characteristic two; its exponents are `0, 1, 2, 5, 6, 7, 9`. -/
theorem cube : (shortWeight k) ^ 3 = 1 + X ^ 1 + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 9 := by
  simp only [shortWeight]
  linear_combination (X ^ 1 + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7) *
    two_eq_zero (k := k)

omit [CharP k 2] in
theorem coeff_shift (F : k[X]) (n : ℕ) :
    (F.comp (X ^ 3)).coeff n = if 3 ∣ n then F.coeff (n / 3) else 0 := by
  rw [← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 3)]

/-- No polynomial satisfies the third equation: the degree would be `12`, and the coefficients at `36`, `30`
and `19` are inconsistent. -/
theorem no_polynomial (F : k[X]) (h : F.comp (X ^ 3) - shortWeight k ^ 3 * F = thirdSide k) : False := by
  have hF : F ≠ 0 := by
    rintro rfl
    have h1 := thirdSide_natDegree (k := k)
    rw [← h] at h1
    simp at h1
  have h9 : (shortWeight k ^ 3).natDegree = 9 := by rw [natDegree_pow, shortWeight_natDegree]
  have hd := natDegree_shift hF (pow_ne_zero 3 (shortWeight_ne_zero (k := k))) (by omega)
  rw [h, thirdSide_natDegree, h9] at hd
  have hd12 : F.natDegree = 12 := by omega
  have zero (n : ℕ) (hn : 12 < n) : F.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have c (n : ℕ) := congrArg (fun P : k[X] => P.coeff n) h
  simp only [cube, coeff_sub, coeff_shift, add_mul, one_mul, coeff_add, coeff_X_pow_mul'] at c
  have c36 := c 36
  have c30 := c 30
  have c19 := c 19
  simp [thirdSide, coeff_X, coeff_X_pow, zero] at c36 c30 c19
  rw [c36, c30] at c19
  simp at c19

end Polynomials

section System
variable {k : Type} [Field k] [CharP k 2]

omit [CharP k 2] in
theorem sig_polynomial (P : k[X]) : sig 3 (rf P) = rf (P.comp (X ^ 3)) := by
  rw [sigEq (by decide)]
  change II174.sub k _ (II174.embed k P) = _
  rw [II174.sub_emb, expand_eq_comp_X_pow]
  rfl

omit [CharP k 2] in
theorem rf_injective : Function.Injective (rf : k[X] → RatFunc k) := IsFractionRing.injective _ _

omit [CharP k 2] in
/-- A rational solution of `σf - M f = P`, with `M` and `P` polynomials, is a polynomial. -/
theorem polynomial_solution {f : RatFunc k} {M P : k[X]} (h : sig 3 f - rf M * f = rf P) :
    ∃ F : k[X], f = rf F ∧ F.comp (X ^ 3) - M * F = P := by
  obtain ⟨F, h1, h2⟩ := II218.clear f 1 M P one_ne_zero (by simp) (by simpa [rf] using h)
  exact ⟨F, h1, by simpa using h2⟩

/-- `D = A (σU - U)`. -/
def parameterWeight (k : Type) [Field k] : k[X] :=
  shortWeight k * ((firstSolution k).comp (X ^ 3) - firstSolution k)

/-- The pair of equations in (R2)(a) has the solution `u_0 = U`, `u_1 = V`. -/
theorem pair_soluble : ∃ u : ℕ → RatFunc k, ChainEquations 2 (sig 3) (rf (shortWeight k))
    (rf (shortWeight k)) (rf (parameterWeight k)) 1 u := by
  have nz : rf (shortWeight k) ≠ 0 := (map_ne_zero_iff _ rf_injective).mpr shortWeight_ne_zero
  rw [chainEquations_one]
  refine ⟨rf (firstSolution k), rf (secondSolution k), ?_, ?_⟩
  · rw [sig_polynomial, eq_div_iff nz, parameterWeight]
    simp only [rf, map_mul, map_sub]
    ring
  · rw [sig_polynomial, sig_polynomial, div_self nz, one_mul]
    have h := congrArg (rf : k[X] → RatFunc k) (second_equation (k := k))
    simp only [rf, map_mul, map_sub, map_pow] at h ⊢
    rw [← h]
    ring

/-- **The third equation has no solution**: the system (`ext:chain-test`) with `h = 2` is insoluble in `k(X)`. -/
theorem third_equation : ¬ ∃ u : ℕ → RatFunc k, ChainEquations 2 (sig 3) (rf (shortWeight k))
    (rf (shortWeight k)) (rf (parameterWeight k)) 2 u := by
  rintro ⟨u, h0, h1⟩
  have nz : rf (shortWeight k) ≠ 0 := (map_ne_zero_iff _ rf_injective).mpr shortWeight_ne_zero
  have cc : (2 : k[X]) = 0 := two_eq_zero
  -- the first unknown is `U + c`
  obtain ⟨F₀, e0, g0⟩ := polynomial_solution (f := u 0) (M := 1)
    (P := (firstSolution k).comp (X ^ 3) - firstSolution k) (by
      have h2 := h0
      rw [eq_div_iff nz, parameterWeight] at h2
      apply mul_right_cancel₀ nz
      simp only [rf, map_mul, map_sub, map_one] at h2 ⊢
      linear_combination h2)
  have fix : (F₀ - firstSolution k).comp (X ^ 3) = F₀ - firstSolution k := by
    rw [sub_comp]
    linear_combination g0
  have deg0 : (F₀ - firstSolution k).natDegree = 0 := by
    have h2 := congrArg natDegree fix
    rw [natDegree_comp, natDegree_X_pow] at h2
    omega
  obtain ⟨c, hc⟩ : ∃ c : k, F₀ = firstSolution k + C c :=
    ⟨_, by rw [← eq_C_of_natDegree_eq_zero deg0]; ring⟩
  -- the second unknown is `V`
  have h2 := h1 0 (by decide)
  simp only [zero_add, pow_one, pow_zero, Nat.add_one_sub_one] at h2
  obtain ⟨F₁, e1, g1⟩ := polynomial_solution (f := u 1) (M := shortWeight k)
    (P := F₀ - (F₀.comp (X ^ 3)) ^ 2) (by
      have h3 : sig 3 (u 1) - rf (shortWeight k) * u 1 = u 0 - sig 3 (u 0) ^ 2 := by
        rw [eq_div_iff nz] at h2
        apply mul_right_cancel₀ nz
        linear_combination h2
      rw [h3, e0, sig_polynomial]
      simp only [rf, map_sub, map_pow])
  have hZ : F₁ = secondSolution k := by
    by_contra hne
    have hz : F₁ - secondSolution k ≠ 0 := sub_ne_zero.mpr hne
    have h3 := natDegree_shift hz (shortWeight_ne_zero (k := k))
      (by rw [shortWeight_natDegree]; omega)
    have h4 : (F₁ - secondSolution k).comp (X ^ 3) - shortWeight k * (F₁ - secondSolution k) =
        C (c - c ^ 2) := by
      have h5 := second_equation (k := k)
      rw [hc] at g1
      simp only [add_comp, C_comp] at g1
      rw [sub_comp, map_sub, map_pow]
      linear_combination g1 - h5 + (-(C c * (firstSolution k).comp (X ^ 3))) * cc
    rw [h4, natDegree_C, shortWeight_natDegree] at h3
    omega
  -- the third unknown would be a polynomial
  have h3 := h1 1 (by decide)
  simp only [Nat.reduceAdd, Nat.reducePow, Nat.add_one_sub_one, pow_one] at h3
  obtain ⟨F₂, -, g2⟩ := polynomial_solution (f := u 2) (M := shortWeight k ^ 3)
    (P := shortWeight k * F₁ - (F₁.comp (X ^ 3)) ^ 2) (by
      have h4 : sig 3 (u 2) - rf (shortWeight k) ^ 3 * u 2 =
          rf (shortWeight k) * u 1 - sig 3 (u 1) ^ 2 := by
        rw [eq_div_iff nz] at h3
        apply mul_right_cancel₀ nz
        linear_combination h3
      have h5 : rf (shortWeight k ^ 3) = rf (shortWeight k) ^ 3 := by simp only [rf, map_pow]
      rw [h5, h4, e1, sig_polynomial]
      simp only [rf, map_sub, map_pow, map_mul])
  rw [hZ, third_side] at g2
  exact no_polynomial F₂ g2

end System

/-- The data of Example 5.14: `ℓ = 2`, `q = 3`, one index, no additional substitution, `g = X/(1-X)`, and the
displayed weights over `ℤ`. -/
def datum : Data 2 3 Unit (fun _ => Unit) :=
  exampleData 2 3 (fun _ => 1 + X + X ^ 3) (fun _ => 1 + X + X ^ 3)
    (fun _ => (1 + X + X ^ 3) * ((X + X ^ 2 + X ^ 3 : ℤ[X]).comp (X ^ 3) - (X + X ^ 2 + X ^ 3)))
    (fun _ _ => 1) (by intros; decide)

section Tests
variable (k : Type) [Field k]

theorem red_A (i : Unit) : red k (datum.A i) = shortWeight k := by
  simp [datum, exampleData, reduce, shortWeight]
theorem red_B (i : Unit) : red k (datum.B i) = shortWeight k := by
  simp [datum, exampleData, reduce, shortWeight]
theorem red_D (i : Unit) : red k (datum.D i) = parameterWeight k := by
  simp [datum, exampleData, reduce, shortWeight, parameterWeight, firstSolution]

variable [CharP k 2]

/-- The roots of `1 + X + X³` have order dividing seven. -/
theorem root_pow {x : kˣ} (h : (shortWeight k).eval (x : k) = 0) : x ^ 7 = 1 := by
  have Z : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  simp only [shortWeight, eval_add, eval_one, eval_X, eval_pow] at h
  linear_combination ((x : k) ^ 4 + (x : k) ^ 2 + (x : k) + 1) * h -
    ((x : k) ^ 5 + (x : k) ^ 4 + (x : k) ^ 3 + (x : k) ^ 2 + (x : k) + 1) * Z

theorem eval_one_ne : (shortWeight k).eval 1 ≠ 0 := by
  have Z : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  simp only [shortWeight, eval_add, eval_one, eval_X, one_pow, eval_pow]
  intro h
  exact one_ne_zero (α := k) (by linear_combination h - Z)

/-- The roots of `1 + X + X³` are simple. -/
theorem root_simple {x : k} (h : (shortWeight k).IsRoot x) : (shortWeight k).rootMultiplicity x = 1 := by
  have Z : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  have pos := (rootMultiplicity_pos (shortWeight_ne_zero (k := k))).mpr h
  by_contra bad
  have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity
    (show 1 < (shortWeight k).rootMultiplicity x by omega)
  simp only [shortWeight, Function.iterate_one, derivative_add, derivative_one, derivative_X,
    derivative_X_pow, IsRoot, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X,
    zero_add, Nat.cast_ofNat, Nat.add_one_sub_one] at h1
  have h2 : (x - 1) ^ 2 = 0 := by linear_combination h1 - (x ^ 2 + x) * Z
  have h3 : x = 1 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h2
    linear_combination this
  subst h3
  exact eval_one_ne k h

theorem periodic_of_root {x : kˣ} (h : (shortWeight k).eval (x : k) = 0) : Periodic 3 x := by
  refine ⟨6, by decide, ?_⟩
  exact (pow_eq_pow_of_modEq (show Nat.ModEq 7 (3 ^ 6) 1 by decide) (root_pow k h)).trans (pow_one _)

variable [IsAlgClosed k]

/-- A root of `1 + X + X³`; it is nonzero, periodic and free. -/
theorem exists_free : ∃ x : kˣ, Free 3 (shortWeight k) x := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (shortWeight k) (by
    intro h
    have h1 := natDegree_eq_zero_iff_degree_le_zero.mpr h.le
    rw [shortWeight_natDegree] at h1
    omega)
  have ne : x ≠ 0 := by
    rintro rfl
    simp [IsRoot, shortWeight] at hx
  exact ⟨Units.mk0 x ne, periodic_of_root k hx, hx, fun y hy h => hy.1 (periodic_of_root k h)⟩

/-- (R3) for the single input `X/(1-X)`: condition (H3) of Proposition 2.9 at depth zero. -/
theorem input_test (i : Unit) : H3 k datum i := by
  have qn : ((3 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k 2]
    decide
  have den : (1 - X : k[X]) ≠ 0 := by
    intro h
    have := congrArg (eval (0 : k)) h
    simp at this
  have mone : (1 - X : k[X]).rootMultiplicity 1 = 1 := by
    have h : (1 - X : k[X]) = C (-1) * (X - C 1) := by simp
    rw [h, rootMultiplicity_mul (by rw [← h]; exact den), rootMultiplicity_C,
      rootMultiplicity_X_sub_C_self]
  have mzero (y : kˣ) (hy : y ≠ 1) : (1 - X : k[X]).rootMultiplicity (y : k) = 0 := by
    apply rootMultiplicity_eq_zero
    simp only [IsRoot, eval_sub, eval_one, eval_X, sub_eq_zero]
    exact fun h => hy (Units.ext h.symm)
  have combo (s : Finset Unit) (r : Unit → k) (nz : ∃ g ∈ s, r g ≠ 0) (y : kˣ) :
      ord (Combo k datum i s r) y = -((1 - X : k[X]).rootMultiplicity (y : k) : ℚ) := by
    obtain ⟨⟨⟩, hg, hr⟩ := nz
    have hs : s = {()} := by
      ext a
      simpa using hg
    have h1 : Combo k datum i s r = II174.embed k (C (r ()) * X) / II174.embed k (1 - X) := by
      rw [Combo, hs, Finset.sum_singleton]
      simp [datum, exampleData, redX, rf, II174.embed]
    have h2 : ¬ (C (r ()) * X : k[X]).IsRoot (y : k) := by simp [IsRoot, hr]
    rw [h1, ord_frac _ _ (mul_ne_zero (C_ne_zero.mpr hr) X_ne_zero) den, rootMultiplicity_eq_zero h2]
    simp
  refine ⟨by rw [red_B]; exact eval_one_ne k, 0, ?_, ?_⟩
  · intro n _ y hy h
    rw [red_B] at h
    have h7 := orderOf_dvd_of_pow_eq_one (root_pow k h)
    have h3 := orderOf_dvd_of_pow_eq_one hy.1
    have h1 : orderOf y ∣ 1 := by
      have hc : Nat.Coprime 7 (3 ^ n) := Nat.Coprime.pow_right n (by decide)
      rw [← hc.gcd_eq_one]
      exact Nat.dvd_gcd h7 h3
    have h2 : y = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
    rw [h2] at h
    exact eval_one_ne k h
  · intro s r nz
    have h := combo s r nz
    refine ⟨⟨1, ⟨by simp, by intro j hj; omega⟩, ?_⟩, ?_, ?_⟩
    · rw [Pole, h, Units.val_one, mone]
      norm_num
    · intro j hj y hy
      rw [Pole, h, mzero y, Nat.cast_zero, neg_zero]
      · exact lt_irrefl _
      · rintro rfl
        exact hy.2 0 (Nat.pos_of_ne_zero hj) (by simp)
    · intro _
      obtain ⟨z, hz⟩ := II174.Orbit.root qn
      have xn : Units.mk0 z (hz.ne_zero (by decide)) ≠ 1 :=
        fun h => hz.ne_one (by decide) (congrArg Units.val h)
      have ev : (shortWeight k).eval z ≠ 0 := by
        have Z : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
        simp only [shortWeight, eval_add, eval_one, eval_X, eval_pow, hz.pow_eq_one]
        intro h1
        exact hz.ne_zero (by decide) (by linear_combination h1 - Z)
      refine ⟨Units.mk0 z (hz.ne_zero (by decide)), ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [pow_one]
        exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz.pow_eq_one)
      · intro j hj
        interval_cases j
        simpa using xn
      · rw [red_A]
        exact ev
      · rw [red_B, h, Units.val_one, mone, rootMultiplicity_eq_zero (show
          ¬ (shortWeight k).IsRoot ((Units.mk0 z (hz.ne_zero (by decide)) : kˣ) : k) from ev)]
        norm_num

/-- **Example 5.14**, first part: the data satisfy the hypotheses of Corollary 5.13, with `h = 2`. -/
theorem third_equation_tests : testsLong k datum := by
  obtain ⟨x, free⟩ := exists_free k
  have an := shortWeight_ne_zero (k := k)
  have mult := root_simple k (x := (x : k)) free.2.1
  have fin : H1 2 3 (fun i => red k (datum.A i)) := by
    obtain ⟨T, hT⟩ := greatestExists (q := 3) an ⟨x, free.1, free.2.1⟩
    apply singleCycles (by decide) _ (fun _ => T)
    intro i
    rw [red_A]
    exact hT
  obtain ⟨r1, r1'⟩ := h1 datum fin
  have dn : parameterWeight k ≠ 0 := by
    refine mul_ne_zero an fun h => ?_
    have h1 := congrArg (fun P : k[X] => P.coeff 9) h
    simp [firstSolution, ← pow_mul, coeff_X_pow, coeff_X] at h1
  have log := (h2 (l := 2) (q := 3) (by decide) (by decide) (shortWeight k) (shortWeight k) 1 an one_ne_zero
    ⟨⟨x, free, by rw [mult]; decide⟩, ⟨x, free, by
      rw [mult, rootMultiplicity_eq_zero (by simp [IsRoot])]
      decide⟩⟩).2
  refine ⟨fun i => ?_, r1, r1', fun i => ⟨⟨2, by decide, ?_⟩, ?_, ?_⟩⟩
  · rw [red_A, red_B, red_D]
    exact mul_ne_zero (mul_ne_zero an an) dn
  · rw [red_A, red_B, red_D]
    exact third_equation
  · rw [red_A]
    exact log
  · exact h3 datum i (by decide) (by decide) (by rw [red_A]; exact an) (by rw [red_B]; exact an)
      (input_test k i)

omit [IsAlgClosed k] in
/-- The hypotheses of the Main Theorem fail for these data: the pair of (R2)(a) is soluble. -/
theorem main_theorem_tests_fail : ¬ tests k datum := by
  intro h
  refine (h.2.2.2 ()).1 ?_
  rw [red_A, red_B, red_D]
  exact chainEquations_one.mp pair_soluble

end Tests
end CandidateII.Joint.Long.ThirdEquation
