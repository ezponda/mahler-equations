import Core.Soluble218
import Core.Example216
import Core.Failure198
import Core.Easy177
import Core.OneDiv174
import Core.Direct230
import Core.Example218
import Core.Compare176
import CandidateII.Local.Remarks

/-!
# Clauses of the local examples of Article II that the theorems on the tests do not state

The theorems `II218.tests24`, `II216.example210` and `II198.example54` say that the data of the examples pass the residual tests (R1)-(R3). The
article also says why. Here are the clauses on the cycle and pole conditions (H1)-(H3), on the free roots, and on words.

* Example 2.5 (`loc:pair`): `example_2_5_H1`, `example_2_5_H3`. The solution `u = X` of the first equation is `II218.soluble`.
* Example 2.7 (`loc:nonperiod`): `example_2_7_vertex`, `example_2_7_pivot`. The root `2` and the constant `c` are in `II218.control26`.
* Section 2, paragraph `loc:redundant`: `greatest_order`.
* Example 2.11 (`loc:example`): `example_2_11_cycle_functions`, `example_2_11_not_distinct`, `example_2_11_H2`, `example_2_11_H3`.
* Example 5.4 (`core:failed-separation`): `example_5_4_cycle`, `example_5_4_free`.
* Section 2, verification of Corollary 1.1 (`main:verif`): `corollary_1_1_root`, `corollary_1_1_pole`.
* Section 2, verification of Corollary 1.2: `corollary_1_2_root`, `corollary_1_2_simple_roots`, `corollary_1_2_minus_one`, `corollary_1_2_pole`.
* Section 6, paragraph `profiles:onerow`: `only_word`, `gcd_ne_zero`.
-/

set_option autoImplicit false
open II106 II174 II175 II177 Polynomial

namespace CandidateII.Local

open private simple generalH3 from Core.Poles177

/-! ### Example 2.5 -/

section Pair
variable (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]

omit [CharP k 2] [IsAlgClosed k] in
private theorem red_pair_A (i : Unit) : red k (II218.data24.A i) = 1 - X := by simp [II218.data24, exampleData, reduce]
omit [CharP k 2] [IsAlgClosed k] in
private theorem red_pair_B (i : Unit) : red k (II218.data24.B i) = 1 := by simp [II218.data24, exampleData, reduce]

/-- **Example 2.5**: the datum satisfies (H1). -/
theorem example_2_5_H1 : H1 2 3 (fun i => red k (II218.data24.A i)) := by
  have an : (1 - X : k[X]) ≠ 0 := by
    intro e
    have := congrArg (eval (0 : k)) e
    simp at this
  obtain ⟨T, ht⟩ := greatestExists (q := 3) an ⟨1, ⟨1, by decide, by simp⟩, by simp⟩
  refine singleCycles (by decide) _ (fun _ => T) fun i => ?_
  rw [red_pair_A]
  exact ht

/-- **Example 2.5**: the datum satisfies (H3). -/
theorem example_2_5_H3 (i : Unit) : H3 k II218.data24 i :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  univH3 k II218.data24 i (fun _ => redX k) (fun _ => rfl) (Function.injective_of_subsingleton _) (red_pair_A k i) (red_pair_B k i)
    (by decide) (by decide)

end Pair

/-! ### Greatest orders -/

open private cmpUpper cmpAttain from Core.Compare176

/-- **Section 2** (`loc:redundant`): let `d` be a nonzero divisor on the torus and `m ≥ 1` prime to `qℓ`. The greatest order of a point in the
support of `x ↦ d(x^m)` is `m L`, where `L` is the greatest order of a point in the support of `d`. -/
theorem greatest_order {k : Type} [Field k] (l q : ℕ) [Fact l.Prime] [CharP k l] [IsAlgClosed k] (torsion : ∀ x : kˣ, 0 < orderOf x)
    (d : kˣ →₀ ℚ) (ne : d ≠ 0) (m : ℕ) (hm : valid l q m) :
    (∀ x : kˣ, d (x ^ m) ≠ 0 → orderOf x ≤ m * II176.maxOrder d) ∧ ∃ y : kˣ, d (y ^ m) ≠ 0 ∧ orderOf y = m * II176.maxOrder d :=
  ⟨cmpUpper torsion d m hm.1, cmpAttain l q torsion d ne m hm⟩

/-! ### Example 2.7 -/

section Nonperiodic
variable {K : Type} [Field K] [CharZero K]

/-- **Example 2.7**: at `(v,w) = (1,0)` the long weight is the constant `1`. -/
theorem example_2_7_weight : weight II218.data26 () ((1, 0) : K × K) 5 = 1 := by
  simp [weight, liftP, II218.data26, liftInt]

/-- **Example 2.7**: the letter `ℓ = 5` is a vertex. -/
theorem example_2_7_vertex : vertex II218.data26 () ((1, 0) : K × K) 5 :=
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  long_is_vertex II218.data26 () ((1, 0) : K × K) (by rw [example_2_7_weight]; exact one_ne_zero)

/-- **Example 2.7**: the pivot condition (1.3) holds at every point and every level, with the vertex `ℓ`. -/
theorem example_2_7_pivot (α : K) (i : ℕ) : LevelCondition II218.data26 () ((1, 0) : K × K) α i :=
  ⟨5, example_2_7_vertex, fun n _ _ => by rw [example_2_7_weight, eval_one]; exact one_ne_zero⟩

end Nonperiodic

/-! ### Example 2.11 -/

section Cubics
variable (k : Type) [Field k] [CharP k 3]

/-- The reductions of `A₁ = z³ + z² - 1` (index `false`) and `A₂ = z³ + z² + z - 1` (index `true`). -/
noncomputable def cubic (i : Bool) : k[X] := if i then X ^ 3 + X ^ 2 + X - 1 else X ^ 3 + X ^ 2 - 1

omit [CharP k 3] in
theorem red_cubic (i : Bool) : red k (II216.datum.A i) = cubic k i := by
  cases i <;> simp [II216.datum, exampleData, reduce, cubic]

omit [CharP k 3] in
private theorem red_cubic_B (i : Bool) : red k (II216.datum.B i) = 1 := by simp [II216.datum, exampleData, reduce]

private theorem three_zero : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3

private theorem cubic_one (i : Bool) : (cubic k i).eval 1 ≠ 0 := by
  have Z := three_zero k
  cases i
  · simp [cubic]
  · simp [cubic]
    intro e
    apply (one_ne_zero : (1 : k) ≠ 0)
    linear_combination Z - e

/-- **Example 2.11**: the roots of the two cubics are periodic of order thirteen. -/
theorem cubic_root (i : Bool) (y : kˣ) (h : (cubic k i).IsRoot (y : k)) : Periodic 2 y ∧ orderOf y = 13 := by
  have Z := three_zero k
  have eq : (y : k) ^ 13 = 1 := by
    let x := (y : k)
    change x ^ 13 = 1
    change (cubic k i).eval x = 0 at h
    cases i <;> simp [cubic] at h
    · linear_combination ((1)*x^0+(1)*x^2+(1)*x^3+(1)*x^4+(-1)*x^5+(-1)*x^6+(1)*x^8+(-1)*x^9+(1)*x^10) * h + ((-1)*x^5+(-1)*x^6+(1)*x^8) * Z
    · linear_combination ((1)*x^0+(1)*x^1+(-1)*x^2+(1)*x^3+(1)*x^4+(1)*x^5+(-1)*x^7+(-1)*x^9+(1)*x^10) * h + ((-1)*x^2+(-1)*x^6+(-1)*x^7+(1)*x^10) * Z
  have py : y ^ 13 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact eq)
  refine ⟨⟨12, by decide, ?_⟩, ?_⟩
  · exact (pow_eq_pow_of_modEq (show Nat.ModEq 13 (2 ^ 12) 1 by decide) py).trans (pow_one _)
  · rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one py) with e | e
    · rw [orderOf_eq_one_iff.mp e] at h
      exact False.elim (cubic_one k i h)
    exact e

/-- **Example 2.11**: all nonzero roots of the two cubics are simple. -/
theorem cubic_simple (i : Bool) (x : kˣ) (hx : (cubic k i).IsRoot (x : k)) : (cubic k i).rootMultiplicity (x : k) = 1 := by
  have Z := three_zero k
  have two : (2 : k) = -1 := by linear_combination Z
  apply simple hx
  have one := cubic_one k i
  cases i
  · simp [IsRoot, cubic, derivative_pow, two]
    intro h
    exact x.ne_zero (by linear_combination (x : k) ^ 2 * Z - h)
  · simp [IsRoot, cubic, derivative_pow, Z, two]
    intro h
    have ex : (x : k) = 1 := by linear_combination -h
    apply one
    rw [← ex]
    exact hx

private theorem cubic_shift (y : kˣ) (hy : Periodic 2 y) :
    (cubic k false).rootMultiplicity ((y ^ 2 : kˣ) : k) = (cubic k true).rootMultiplicity (y : k) := by
  have Z := three_zero k
  have neg : ¬ (cubic k true).IsRoot ((-y : kˣ) : k) := by
    intro hneg
    have h1 := (cycleOrder (by decide : 2 ≤ 2) hy).2
    have h2 := (cubic_root k true _ hneg).2
    have e : y ^ 13 = 1 := by
      have h3 := pow_orderOf_eq_one (-y)
      rw [h2] at h3
      have d : orderOf y ∣ 2 * 13 := orderOf_dvd_of_pow_eq_one (by
        rw [pow_mul, ← neg_sq y, ← pow_mul, Nat.mul_comm, pow_mul, h3, one_pow])
      obtain ⟨j, hj⟩ := h1.symm.dvd_of_dvd_mul_left d
      rw [hj, pow_mul, pow_orderOf_eq_one, one_pow]
    have u := pow_orderOf_eq_one (-y)
    rw [h2, show (-y) ^ 13 = -(y ^ 13) by rw [Odd.neg_pow (by decide : Odd 13)], e] at u
    have v : (-1 : k) = 1 := by simpa using congrArg Units.val u
    apply (one_ne_zero : (1 : k) ≠ 0)
    linear_combination Z + v
  have fac : (cubic k false).eval ((y ^ 2 : kˣ) : k) = -(cubic k true).eval (y : k) * (cubic k true).eval ((-y : kˣ) : k) := by
    simp [cubic]
    linear_combination - (y : k) ^ 2 * Z
  have iff : (cubic k false).IsRoot ((y ^ 2 : kˣ) : k) ↔ (cubic k true).IsRoot (y : k) := by
    unfold IsRoot at *
    rw [fac, mul_eq_zero, neg_eq_zero, or_iff_left neg]
  by_cases r : (cubic k true).IsRoot (y : k)
  · rw [cubic_simple k _ _ (iff.mpr r), cubic_simple k _ _ r]
  rw [rootMultiplicity_eq_zero (mt iff.mp r), rootMultiplicity_eq_zero r]

/-- **Example 2.11**: at the test sites `m = m' = 1` the two cycle functions are equal. -/
theorem example_2_11_cycle_functions (x : kˣ) (n : ℕ) (hx : Period 2 x n) :
    cyc 2 (red k (II216.datum.A false)) 1 x n = cyc 2 (red k (II216.datum.A true)) 1 x n := by
  rw [red_cubic, red_cubic]
  let f (i : ℕ) := ((cubic k false).rootMultiplicity ((x ^ (2 ^ i) : kˣ) : k) : ℚ)
  have E := Finset.sum_range_sub f n
  have en : f n = f 0 := by simp only [f, hx.2, pow_zero, pow_one]
  rw [en, sub_self, Finset.sum_sub_distrib, sub_eq_zero] at E
  simp only [cyc, pow_one]
  refine E.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  have per : Periodic 2 (x ^ (2 ^ i)) := ⟨n, hx.1, by rw [← pow_mul, Nat.mul_comm, pow_mul, hx.2]⟩
  unfold f
  rw [pow_succ 2 i, pow_mul, cubic_shift k _ per]

/-- **Example 2.11**: (H1) fails at the test sites `m = m' = 1` of the two indices. -/
theorem example_2_11_not_distinct : ¬ Distinct 2 (red k (II216.datum.A false)) (red k (II216.datum.A true)) 1 1 := by
  intro h
  obtain ⟨x, n, hx, ne⟩ := h 1
  rw [one_mul] at ne
  exact ne (example_2_11_cycle_functions k x n hx)

variable [IsAlgClosed k]

/-- **Example 2.11**: (H2) holds, with a free simple root. -/
theorem example_2_11_H2 (i : Bool) : H2 3 2 (red k (II216.datum.A i)) (red k (II216.datum.D i)) := by
  rw [red_cubic, show red k (II216.datum.D i) = 1 from red_cubic_B k i]
  obtain ⟨x, hx⟩ : ∃ x : kˣ, (cubic k i).IsRoot (x : k) := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (cubic k i) (by
      intro h
      have e := coeff_eq_zero_of_degree_lt (p := cubic k i) (n := 3) (by rw [h]; decide)
      cases i <;> simp [cubic, coeff_X_pow, coeff_X, coeff_one] at e)
    have ne : x ≠ 0 := by
      intro e
      subst x
      cases i <;> simp [IsRoot, cubic] at hx
    exact ⟨Units.mk0 x ne, hx⟩
  have free : Free 2 (cubic k i) x := ⟨(cubic_root k i x hx).1, hx, fun y hy ey => hy.1 (cubic_root k i y ey).1⟩
  exact ⟨⟨x, free, by simp [cubic_simple k i x hx]⟩, x, free, by simp [cubic_simple k i x hx]⟩

omit [IsAlgClosed k] in
/-- **Example 2.11**: (H3) holds. -/
theorem example_2_11_H3 (i : Bool) : H3 k II216.datum i := by
  have Z := three_zero k
  refine generalH3 k II216.datum i (fun _ => redX k) (fun _ => rfl) (Function.injective_of_subsingleton _)
    (by simp [red_cubic_B]) (by simp [red_cubic_B]) ?_
  intro e he
  refine ⟨-1, ⟨by norm_num, fun j hj => ?_⟩, ?_, ?_⟩
  · interval_cases j
    intro h
    have m : (-1 : k) = 1 := by simpa using congrArg Units.val h
    apply (one_ne_zero : (1 : k) ≠ 0)
    linear_combination Z + m
  · rw [red_cubic]
    intro h
    have := (cubic_root k i _ h).2
    have d := orderOf_dvd_of_pow_eq_one (show (-1 : kˣ) ^ 2 = 1 by simp)
    rw [this] at d
    norm_num at d
  · rw [red_cubic_B, rootMultiplicity_eq_zero (by simp [IsRoot]), Nat.cast_zero, mul_zero]
    exact ne_of_lt (by norm_num; positivity)

end Cubics

/-! ### Example 5.4 -/

section Separation
variable (k : Type) [Field k] [CharP k 11]

private theorem cast11 (a b : ZMod 11) (h : a ≠ b) : ZMod.castHom (show 11 ∣ 11 from dvd_refl _) k a ≠ ZMod.castHom (dvd_refl _) k b :=
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  fun e => h ((ZMod.castHom (show 11 ∣ 11 from dvd_refl _) k).injective e)

private theorem eleven : (11 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 11

/-- **Example 5.4**: modulo eleven the roots of `A = (z-3)(z²-3)` are `3, 5, 6`; the fourth power exchanges `3` and `4`, and sends `5` and `6`
to `9`, which is outside that cycle. -/
theorem example_5_4_cycle :
    red k (II198.datum.A ()) = (X - 3) * ((X - 5) * (X - 6)) ∧ (3 : k) ^ 4 = 4 ∧ (4 : k) ^ 4 = 3 ∧ (5 : k) ^ 4 = 9 ∧ (6 : k) ^ 4 = 9 ∧
      (9 : k) ≠ 3 ∧ (9 : k) ≠ 4 := by
  have Z := eleven k
  have ZP : (11 : k[X]) = 0 := by
    have := congrArg (C : k → k[X]) Z
    simpa [map_ofNat] using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have A : red k (II198.datum.A ()) = (X - 3) * (X ^ 2 - 3) := by simp [II198.datum, exampleData, reduce]
    rw [A]
    linear_combination (X - 3) * (X - 3) * ZP
  · linear_combination 7 * Z
  · linear_combination 23 * Z
  · linear_combination 56 * Z
  · linear_combination 117 * Z
  · simpa [map_ofNat] using cast11 k 9 3 (by decide)
  · simpa [map_ofNat] using cast11 k 9 4 (by decide)

/-- **Example 5.4**: `3` is a free root. -/
theorem example_5_4_free : ∃ x : kˣ, (x : k) = 3 ∧ Free 4 (red k (II198.datum.A ())) x := by
  obtain ⟨A, c, d, e5, e6, n3, n4⟩ := example_5_4_cycle k
  have nz : (3 : k) ≠ 0 := by simpa [map_ofNat] using cast11 k 3 0 (by decide)
  refine ⟨Units.mk0 3 nz, rfl, ⟨2, by decide, Units.ext ?_⟩, ?_, fun y h e => ?_⟩
  · rw [Units.val_pow_eq_pow_val, show 4 ^ 2 = 4 * 4 by decide, pow_mul]
    exact (congrArg (· ^ 4) c).trans d
  · rw [A]
    simp
  · have e' : (y : k) = 3 ∨ (y : k) = 5 ∨ (y : k) = 6 := by
      rw [A] at e
      simpa [sub_eq_zero] using e
    obtain ⟨n, hn⟩ := h.2
    have hn' : (y : k) ^ 4 ^ n = 3 := by
      have := congrArg Units.val hn
      simpa using this
    rcases e' with e' | e'
    · exact h.1 (by
        rw [show y = Units.mk0 3 nz from Units.ext e']
        refine ⟨2, by decide, Units.ext ?_⟩
        rw [Units.val_pow_eq_pow_val, show 4 ^ 2 = 4 * 4 by decide, pow_mul]
        exact (congrArg (· ^ 4) c).trans d)
    have four : (y : k) ^ 4 = 9 := by rcases e' with e' | e' <;> rw [e'] <;> assumption
    have nine : (9 : k) ^ 4 = 5 := by linear_combination 596 * eleven k
    have n5 : (5 : k) ≠ 3 := by simpa [map_ofNat] using cast11 k 5 3 (by decide)
    have n6 : (6 : k) ≠ 3 := by simpa [map_ofNat] using cast11 k 6 3 (by decide)
    have orbit (i : ℕ) : (y : k) ^ 4 ^ (i + 1) = 9 ∨ (y : k) ^ 4 ^ (i + 1) = 5 := by
      induction i with
      | zero => exact .inl (by simpa using four)
      | succ i ih =>
        rw [pow_succ 4 (i + 1), pow_mul]
        rcases ih with a | a
        · exact .inr (by rw [a, nine])
        · exact .inl (by rw [a, e5])
    cases n with
    | zero =>
      rw [pow_zero, pow_one] at hn'
      rcases e' with e' | e'
      · exact n5 (e'.symm.trans hn')
      · exact n6 (e'.symm.trans hn')
    | succ n =>
      rcases orbit n with a | a
      · exact n3 (a.symm.trans hn')
      · exact n5 (a.symm.trans hn')

end Separation

/-! ### Verification of Corollary 1.1 -/

section Universal
variable (k : Type) [Field k]

/-- **Section 2, Corollary 1.1**: the root `1` of the reduction of `1 - z` is free and simple, and the reduction of `B = 1` has order zero at
every point. -/
theorem corollary_1_1_root {l q : ℕ} :
    Free q (red k ((universal l q).A ())) 1 ∧ (red k ((universal l q).A ())).rootMultiplicity 1 = 1 ∧
      ∀ ζ : k, (red k ((universal l q).B ())).rootMultiplicity ζ = 0 := by
  have a : red k ((universal l q).A ()) = 1 - X := by simp [universal, exampleData, reduce]
  have b : red k ((universal l q).B ()) = 1 := by simp [universal, exampleData, reduce]
  rw [a, b]
  refine ⟨⟨⟨1, one_pos, one_pow _⟩, by simp, fun y hy e => ?_⟩, simple (by simp [IsRoot]) (by simp [IsRoot]), fun ζ =>
    rootMultiplicity_eq_zero (by simp [IsRoot])⟩
  have : y = 1 := by
    rw [eval_sub, eval_one, eval_X, sub_eq_zero] at e
    exact Units.ext e.symm
  exact hy.1 ⟨1, one_pos, by rw [this, one_pow]⟩

/-- **Section 2, Corollary 1.1**: the reduced input `z/(1-z)` has a pole of order one at `1`. -/
theorem corollary_1_1_pole {l q : ℕ} : ord (Input k (universal l q) () ()) 1 = -1 := by
  have p : red k ((universal l q).p () ()) = X := redX k
  have den : (1 - X : k[X]) ≠ 0 := by
    intro h
    have := congrArg (eval (0 : k)) h
    simp at this
  have one : (1 - X : k[X]).rootMultiplicity 1 = 1 := simple (by simp [IsRoot]) (by simp [IsRoot])
  have h := ord_frac (X : k[X]) ((1 - X ^ 1) ^ 1) X_ne_zero (by simpa using den) 1
  rw [Input, p]
  refine h.trans ?_
  rw [pow_one, pow_one, Units.val_one, one, rootMultiplicity_eq_zero (by simp [IsRoot])]
  norm_num

end Universal

/-! ### Verification of Corollary 1.2 -/

section Weighted
open private fa_root from Core.Family177
variable (k : Type) [Field k] [CharP k 3] {c m : ℕ}

private theorem cast_ne (cop : c.Coprime 6) : (c : k) ≠ 0 := fun e =>
  Nat.prime_three.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) cop).symm ((CharP.cast_eq_zero_iff k 3 c).mp e)

/-- **Section 2, Corollary 1.2**: `1` is a free simple root of the reduction `(1-X)Σ_c²` of `A_c`. -/
theorem corollary_1_2_root (cop : c.Coprime 6) : Free 2 (fa k c) 1 ∧ (fa k c).rootMultiplicity 1 = 1 := by
  refine ⟨⟨⟨1, by decide, one_pow _⟩, by simp [fa], fun y hy he => ?_⟩, simple (by simp [IsRoot, fa]) ?_⟩
  · have hc : Nat.Coprime 2 c := (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) cop).symm
    have cp : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; norm_num [Nat.Coprime] at cop)
    exact hy.1 ⟨_, Nat.totient_pos.mpr cp, (pow_eq_pow_of_modEq (Nat.ModEq.pow_totient hc) ((fa_root k y).mp he)).trans (pow_one _)⟩
  · simp [IsRoot, fa, derivative_mul, eval_geom_sum, cast_ne k cop]

/-- **Section 2, Corollary 1.2**: the multiplicities of the roots of the reduction of `A_c`: one at `1`, two at the other `c`-th roots of unity. -/
theorem corollary_1_2_multiplicity [DecidableEq kˣ] (cop : c.Coprime 6) (y : kˣ) :
    (fa k c).rootMultiplicity (y : k) = if y = 1 then 1 else if y ^ c = 1 then 2 else 0 := by
  split_ifs with h1 hc
  · rw [h1]
    exact (corollary_1_2_root k cop).2
  · have y1 : (y : k) ≠ 1 := fun e => h1 (Units.ext e)
    have yc : (y : k) ^ c = 1 := by rw [← Units.val_pow_eq_pow_val, hc, Units.val_one]
    let S : k[X] := ∑ j ∈ Finset.range c, X ^ j
    have gs : S * (X - C 1) = X ^ c - 1 := by rw [C_1]; exact geom_sum_mul X c
    have total : (X ^ c - 1 : k[X]).rootMultiplicity (y : k) = 1 := by
      refine simple (by simp [IsRoot, yc]) ?_
      simp [IsRoot, derivative_X_pow, cast_ne k cop]
    have nz : S * (X - C 1) ≠ 0 := by
      intro e
      rw [← gs, e, rootMultiplicity_zero] at total
      exact absurd total (by decide)
    have Sn : S ≠ 0 := left_ne_zero_of_mul nz
    have S1 : S.rootMultiplicity (y : k) = 1 := by
      rw [← gs, rootMultiplicity_mul nz, rootMultiplicity_eq_zero (p := X - C 1) (by simpa [IsRoot, sub_eq_zero] using y1), add_zero] at total
      exact total
    change ((1 - X) * S ^ 2).rootMultiplicity (y : k) = 2
    rw [rootMultiplicity_mul (fa_ne k cop), root_pow _ Sn, S1,
      rootMultiplicity_eq_zero (p := (1 - X : k[X])) (by simpa [IsRoot, sub_eq_zero] using Ne.symm y1)]
  · exact rootMultiplicity_eq_zero fun h => hc ((fa_root k y).mp h)

/-- **Section 2, Corollary 1.2**: let `m` be prime to `3`. A nonzero root `ζ` of `A_c(x^m)` modulo three has multiplicity `2 - [ζ^m = 1]`: the
simple roots are exactly the `m`-th roots of unity. -/
theorem corollary_1_2_simple_roots [DecidableEq kˣ] (cop : c.Coprime 6) (hm : valid 3 2 m) (y : kˣ) :
    (expand k m (fa k c)).rootMultiplicity (y : k) = (if y ^ m = 1 then 1 else if y ^ (c * m) = 1 then 2 else 0) ∧
      ((expand k m (fa k c)).rootMultiplicity (y : k) = 1 ↔ y ^ m = 1) := by
  have mn : (m : k) ≠ 0 := fun e =>
    Nat.prime_three.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right (by decide : 3 ∣ 2 * 3) hm.2).symm ((CharP.cast_eq_zero_iff k 3 m).mp e)
  have h : (expand k m (fa k c)).rootMultiplicity (y : k) = if y ^ m = 1 then 1 else if y ^ (c * m) = 1 then 2 else 0 := by
    rw [root_expand _ (fa_ne k cop) _ y.ne_zero m mn, ← Units.val_pow_eq_pow_val, corollary_1_2_multiplicity k cop, ← pow_mul, mul_comm m c]
  refine ⟨h, ?_⟩
  rw [h]
  split_ifs with a b <;> simp [a]

/-- **Section 2, Corollary 1.2**: the reduction of `B_c = 1 + z^c` has a zero of order one at `-1`. -/
theorem corollary_1_2_minus_one (cop : c.Coprime 6) : (1 + X ^ c : k[X]).rootMultiplicity (-1) = 1 := by
  have odd : Odd c := Nat.Coprime.odd_of_right (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) cop)
  refine simple (by simp [IsRoot, odd.neg_one_pow]) ?_
  simp [IsRoot, derivative_X_pow, cast_ne k cop]

omit [CharP k 3] in
/-- **Section 2, Corollary 1.2**: the input of index `e` has a pole of order `e` at `1`, so different inputs have poles of different orders; and
`3 ≠ 2e` for every positive integer `e`. -/
theorem corollary_1_2_pole (i : Sites) (e : Exponents) : ord (Input k many i e) 1 = -(e.val : ℚ) ∧ 3 ≠ 2 * e.val := by
  refine ⟨?_, by omega⟩
  have p : red k (many.p i e) = X := redX k
  have den : (1 - X : k[X]) ≠ 0 := by
    intro h
    have := congrArg (eval (0 : k)) h
    simp at this
  have one : (1 - X : k[X]).rootMultiplicity 1 = 1 := simple (by simp [IsRoot]) (by simp [IsRoot])
  have h := ord_frac (X : k[X]) ((1 - X ^ 1) ^ e.val) X_ne_zero (pow_ne_zero _ (by simpa using den)) 1
  rw [Input, p]
  refine h.trans ?_
  rw [pow_one, Units.val_one, root_pow _ den, one, rootMultiplicity_eq_zero (by simp [IsRoot])]
  simp

end Weighted

/-! ### Words -/

section Words
open II228 II229
variable {K : Type} [Field K] {q m M : ℕ} (a : Alphabet K q m M)

/-- **Section 6** (`profiles:onerow`): the word with all letters equal to `m` is the only word of length `H` with product `m^H`. -/
theorem only_word {H : ℕ} (w : Fin H → ℕ) (hw : ∀ i, w i ∈ a.S) : ∏ i, w i = m ^ H ↔ ∀ i, w i = m := by
  constructor
  · intro h i
    by_contra ne
    have lt : ∏ _i : Fin H, m < ∏ i, w i :=
      Finset.prod_lt_prod₀ (fun _ _ => a.pm) (fun j _ => (a.bounds _ (hw j)).1)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (a.bounds _ (hw i)).1 (Ne.symm ne)⟩
    rw [h] at lt
    simp at lt
  · intro h
    simp [h]

/-- **Section 6** (`profiles:onerow`): `P_{m^H} ≠ 0`, hence every greatest common divisor `g_H` of the `P_b` is nonzero. -/
theorem gcd_ne_zero (nz : a.A m ≠ 0) (H : ℕ) {G : K[X]} (gcd : ∀ D, D ∣ G ↔ ∀ n, D ∣ merged a H n) : G ≠ 0 := by
  rintro rfl
  exact minimum a nz H (zero_dvd_iff.mp ((gcd 0).mp dvd_rfl (m ^ H)))

end Words

end CandidateII.Local
