import Core.Project177
import Core.HOne175
import Core.Free175
import Core.Cycle175
import Core.Pair254

/-!
# Families for which exactly one residual test fails

Article II, Section 5.4 (`sec:tests`), `q = 2`, `ℓ = 3`, reductions over an algebraically closed field of
characteristic three. This file decides the tests; the independence of the values is in
`CandidateII.Joint.FailingTestsValues`.

* `base`: `A = 1 - X`, `D = B = 1`, inputs `X, X², X⁴, X⁶`. `base_tests`: (R1), (R2), (R3) hold.
* `twoIndices`: the triple of `base` and `(A, D, B) = (X(1-X), X, X⁵)`, both with the input `X`. Only (R1) fails.
* `dilated`: `A = 1 - X³`, `D = B = 1`, input `X³`. Only (R2) fails.
* `dependent`: the weights of `base` with the input `X - X² + X³ + 3X⁴ - X⁶`. Only (R3) fails.

An input `P ∈ Xℤ[X]` is written as `P (1-X) / (1-X)`, since the inputs of a datum have the form `p/(1-X^a)^b`
with `a, b ≥ 1`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Failing
open Polynomial II106 II174 II175 II177

local instance primeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

section Split
variable {l q : ℕ} [Fact l.Prime] {I : Type} {G : I → Type} (C : Type) [Field C] (t : Data l q I G)

/-- The standing condition `Ā B̄ D̄ ≠ 0`. -/
def Standing : Prop := ∀ i, red C (t.A i) * red C (t.B i) * red C (t.D i) ≠ 0

/-- (R1): the classes of the divisors do not vanish and are not proportional at different sites. -/
def TestOne : Prop :=
  (∀ i m, valid l q m → ¬ cob q (divA t i m : Cˣ → ℚ)) ∧
  ∀ i m j n, valid l q m → valid l q n → (i, m) ≠ (j, n) →
    ∀ r : ℚ, 0 < r → ¬ cob q (fun y : Cˣ => divA t i m y - r * divA t j n y)

/-- (R2): the pair (a) and the logarithmic equation (b) have no solution. -/
def TestTwo : Prop :=
  ∀ i, (¬ ∃ u v : RatFunc C, sig q u - u = rf (red C (t.D i)) / rf (red C (t.A i)) ∧
      sig q v - rf (red C (t.A i)) ^ (l - 1) * v =
        rf (red C (t.B i)) / rf (red C (t.A i)) * (u - (sig q u) ^ l)) ∧
    ∀ n : Fin l, ¬ ∃ f : RatFunc C, (q : RatFunc C) * sig q f - f =
      rf (X * derivative (red C (t.A i))) / rf (red C (t.A i)) + (n.val : RatFunc C)

/-- (R3): no nonzero combination of the reduced inputs is a value of the reduced operator at a rational function
that vanishes at zero. -/
def TestThree : Prop :=
  ∀ i, ∀ s : Finset (G i), ∀ r : G i → C, (∃ g ∈ s, r g ≠ 0) →
    ¬ ∃ f : RatFunc C, f.denom.eval 0 ≠ 0 ∧ f.num.eval 0 = 0 ∧
      f - rf (red C (t.A i)) * sig q f - rf (red C (t.B i)) * (sig q f) ^ l =
        ∑ g ∈ s, rf (Polynomial.C (r g) * red C (t.p i g)) / rf ((1 - X ^ (t.a i g)) ^ (t.b i g))

omit [Fact l.Prime] in
/-- The hypotheses of the Main Theorem are the standing condition and the three tests. -/
theorem tests_iff : tests C t ↔ Standing C t ∧ TestOne C t ∧ TestTwo C t ∧ TestThree C t :=
  ⟨fun h => ⟨h.1, ⟨h.2.1, h.2.2.1⟩, fun i => ⟨(h.2.2.2 i).1, (h.2.2.2 i).2.1⟩, fun i => (h.2.2.2 i).2.2⟩,
    fun h => ⟨h.1, h.2.1.1, h.2.1.2, fun i => ⟨(h.2.2.1 i).1, (h.2.2.1 i).2, h.2.2.2 i⟩⟩⟩

end Split

/-- Data over `ℤ` with polynomial inputs, `ℓ = 3`, `q = 2`, no additional substitution. -/
def polyData {I : Type} {G : I → Type} (A D B : I → ℤ[X]) (g : ∀ i, G i → ℤ[X])
    (h0 : ∀ i x, (g i x).eval 0 = 0) : Data 3 2 I G where
  A i := liftInt (A i)
  B i := liftInt (B i)
  D i := liftInt (D i)
  more _ := ∅
  P _ _ := 0
  p i x := liftInt (g i x * (1 - X))
  a _ _ := 1
  b _ _ := 1
  ok i := by
    refine ⟨integral _ _, integral _ _, integral _ _, by simp, fun x => ⟨integral _ _, ?_, one_pos, one_pos⟩⟩
    have h : (liftInt (g i x * (1 - X))).eval 0 = ((g i x * (1 - X)).eval 0 : ℤ) := by
      rw [liftInt, eval_zero_map]
      rfl
    rw [h, eval_mul, h0, zero_mul, Int.cast_zero]

/-- The exponents of the four inputs of `base`. -/
def exponent : Fin 4 → ℕ := ![1, 2, 4, 6]

/-- `H_g = g + (1 - z + w) H_g(z²) + v H_g(z⁶)` for `g = z, z², z⁴, z⁶`. -/
def base : Data 3 2 Unit (fun _ => Fin 4) :=
  polyData (fun _ => 1 - X) (fun _ => 1) (fun _ => 1) (fun _ i => X ^ exponent i) (fun _ i => by
    fin_cases i <;> simp [exponent])

/-- Two indices: the triple of `base` and `(X(1-X), X, X⁵)`, each with the input `X`. -/
def twoIndices : Data 3 2 Bool (fun _ => Unit) :=
  polyData (fun c => cond c (X * (1 - X)) (1 - X)) (fun c => cond c X 1) (fun c => cond c (X ^ 5) 1)
    (fun _ _ => X) (fun _ _ => by simp)

/-- The equation of `H_1(z³)`: the short weight is `1 - X³ + w`, the input is `X³`. -/
def dilated : Data 3 2 Unit (fun _ => Unit) :=
  polyData (fun _ => 1 - X ^ 3) (fun _ => 1) (fun _ => 1) (fun _ _ => X ^ 3) (fun _ _ => by simp)

/-- The weights of `base` and the input `X - X² + X³ + 3X⁴ - X⁶`. -/
def dependent : Data 3 2 Unit (fun _ => Unit) :=
  polyData (fun _ => 1 - X) (fun _ => 1) (fun _ => 1) (fun _ _ => X - X ^ 2 + X ^ 3 + 3 * X ^ 4 - X ^ 6)
    (fun _ _ => by simp)

variable (k : Type) [Field k]

section Reductions
variable {I : Type} {G : I → Type} (A D B : I → ℤ[X]) (g : ∀ i, G i → ℤ[X]) (h0 : ∀ i x, (g i x).eval 0 = 0)

theorem red_A (i : I) : red k ((polyData A D B g h0).A i) = (A i).map (Int.castRingHom k) := reduce k _
theorem red_B (i : I) : red k ((polyData A D B g h0).B i) = (B i).map (Int.castRingHom k) := reduce k _
theorem red_D (i : I) : red k ((polyData A D B g h0).D i) = (D i).map (Int.castRingHom k) := reduce k _

theorem rf_injective : Function.Injective (rf : k[X] → RatFunc k) := IsFractionRing.injective _ _

theorem one_sub_ne : (1 - X : k[X]) ≠ 0 := by
  intro h
  simpa using congrArg (eval (0 : k)) h

/-- The reduced input `p/(1-X)` is the reduction of the polynomial `g`. -/
theorem input_term (i : I) (x : G i) (c : k) :
    rf (C c * red k ((polyData A D B g h0).p i x)) /
      rf ((1 - X ^ ((polyData A D B g h0).a i x)) ^ ((polyData A D B g h0).b i x)) =
    rf (C c * (g i x).map (Int.castRingHom k)) := by
  have h1 : red k ((polyData A D B g h0).p i x) = (g i x).map (Int.castRingHom k) * (1 - X) := by
    refine (reduce k _).trans ?_
    simp
  have h2 : ((1 : k[X]) - X ^ ((polyData A D B g h0).a i x)) ^ ((polyData A D B g h0).b i x) = 1 - X := by
    simp [polyData]
  have h3 : algebraMap k[X] (RatFunc k) (1 - X) ≠ 0 :=
    (map_ne_zero_iff _ (rf_injective k)).mpr (one_sub_ne k)
  rw [h1, h2, ← mul_assoc]
  change algebraMap k[X] (RatFunc k) (_ * (1 - X)) / _ = algebraMap k[X] (RatFunc k) _
  rw [map_mul]
  exact mul_div_cancel_right₀ _ h3

end Reductions

section Rational
variable {k}

/-- A rational function regular at zero stays regular after multiplication by a polynomial; if the polynomial vanishes
at zero, so does the product. -/
theorem regular_mul {f : RatFunc k} (h0 : f.denom.eval 0 ≠ 0) {P : k[X]} (hP : P.eval 0 = 0) :
    (rf P * f).denom.eval 0 ≠ 0 ∧ (rf P * f).num.eval 0 = 0 := by
  have d1 : (rf P : RatFunc k).denom = 1 := RatFunc.denom_algebraMap P
  have n1 : (rf P : RatFunc k).num = P := RatFunc.num_algebraMap P
  have h1 : (rf P * f).denom.eval 0 ≠ 0 := by
    obtain ⟨c, hc⟩ := RatFunc.denom_mul_dvd (rf P) f
    intro h
    apply h0
    have h2 := congrArg (eval 0) hc
    rwa [d1, one_mul, eval_mul, h, zero_mul] at h2
  refine ⟨h1, ?_⟩
  have h2 := congrArg (eval 0) (RatFunc.num_denom_mul (rf P) f)
  rw [d1, n1, one_mul, eval_mul, eval_mul, eval_mul, hP, zero_mul, zero_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_right h0

theorem sig_poly (P : k[X]) : sig 2 (rf P) = rf (P.comp (X ^ 2)) := by
  simp [rf, sig]

variable [IsAlgClosed k]

/-- **The pole and degree argument of Proposition 2.6** for `q = 2`, `ℓ = 3`, `B̄ = 1`, `deg Ā < 4`: a normalized rational
solution with polynomial output of degree at most six is `f = aX`. -/
theorem rational_solution {A g : k[X]} (hA : A.natDegree < 4) {f : RatFunc k} (h0 : f.denom.eval 0 ≠ 0)
    (hf : f.num.eval 0 = 0) (hg : g.natDegree ≤ 6)
    (e : f - rf A * sig 2 f - rf 1 * (sig 2 f) ^ 3 = rf g) :
    ∃ a : k, C a * X - A * (C a * X ^ 2) - (C a * X ^ 2) ^ 3 = g := by
  have H := II172.polynomial (p := 3) (q := 2) (A := A) (B := 1) (by decide) (by decide) one_ne_zero
    (fun x _ => by rw [rootMultiplicity_eq_zero (by simp [IsRoot])]; decide) f h0 e
  let F := f.num
  have E : II172.op 3 2 A 1 F = g := by
    have r : rf F - rf A * sig 2 (rf F) - rf 1 * (sig 2 (rf F)) ^ 3 = rf g := by
      rw [show rf F = f from H.symm]
      exact e
    rw [sig_poly] at r
    apply rf_injective k
    rw [← r]
    simp [rf, II172.op]
  have hd : F.natDegree ≤ 1 := by
    by_contra h
    have deg := II172.degOp (p := 3) (q := 2) (A := A) (B := 1) one_ne_zero (by decide) (by decide)
      (by rw [natDegree_one]; omega) (f := F) (by omega)
    rw [E, natDegree_one] at deg
    omega
  have hF : F = C (F.coeff 1) * X := by
    have h := eq_X_add_C_of_natDegree_le_one hd
    rw [coeff_zero_eq_eval_zero, show F.eval 0 = 0 from hf, map_zero, add_zero] at h
    exact h
  refine ⟨F.coeff 1, ?_⟩
  rw [← E]
  conv_rhs => rw [hF]
  simp [II172.op]

omit [IsAlgClosed k] in
/-- `T(aX) = aX - aX² + aX³ - a³X⁶` for `T(f) = f - (1-X)σf - (σf)³`. -/
theorem value_at_linear (a : k) : C a * X - (1 - X) * (C a * X ^ 2) - (C a * X ^ 2) ^ 3 =
    C a * X ^ 1 - C a * X ^ 2 + C a * X ^ 3 - C (a ^ 3) * X ^ 6 := by
  rw [map_pow]
  ring

/-- The term in `X³` forces `a = 0`: a nonzero polynomial of degree at most six without term in `X³` is not a
value of `T` at a normalized rational function. -/
theorem no_cubic_term {g : k[X]} (hg : g.natDegree ≤ 6) (h3 : g.coeff 3 = 0) {f : RatFunc k}
    (h0 : f.denom.eval 0 ≠ 0) (hf : f.num.eval 0 = 0)
    (e : f - rf (1 - X) * sig 2 f - rf 1 * (sig 2 f) ^ 3 = rf g) : g = 0 := by
  have dA : (1 - X : k[X]).natDegree < 4 :=
    lt_of_le_of_lt (natDegree_sub_le_of_le (natDegree_one.le.trans zero_le_one) natDegree_X_le) (by decide)
  obtain ⟨a, ha⟩ := rational_solution dA h0 hf hg e
  rw [value_at_linear] at ha
  have h := congrArg (fun P : k[X] => P.coeff 3) ha
  simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, h3] at h
  norm_num at h
  rw [← ha, h]
  simp

end Rational

section Weights
variable [CharP k 3]

theorem three_eq_zero : (3 : k[X]) = 0 := by
  have h : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
  have h1 := congrArg (C : k → k[X]) h
  simpa only [map_ofNat, map_zero] using h1

variable {k} in
omit [CharP k 3] in
theorem root_one {y : k} (h : (1 - X : k[X]).eval y = 0) : y = 1 := by
  rw [eval_sub, eval_one, eval_X] at h
  exact (sub_eq_zero.mp h).symm

variable {k} in
theorem root_cube {y : k} (h : (1 - X ^ 3 : k[X]).eval y = 0) : y = 1 := by
  have Z : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
  simp only [eval_sub, eval_one, eval_pow, eval_X] at h
  have h1 : (y - 1) ^ 3 = 0 := by linear_combination (y - y ^ 2) * Z - h
  exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp h1)

omit [CharP k 3] in
theorem mult_one : (1 - X : k[X]).rootMultiplicity 1 = 1 := by
  have h : (1 - X : k[X]) = C (-1) * (X - C 1) := by simp
  rw [h, rootMultiplicity_mul (by rw [← h]; exact one_sub_ne k), rootMultiplicity_C,
    rootMultiplicity_X_sub_C_self]

omit [CharP k 3] in
theorem periodic_one : Periodic 2 (1 : kˣ) := ⟨1, one_pos, one_pow _⟩

omit [CharP k 3] in
/-- (R2) for the second triple of `twoIndices`, through the free simple root `1`. -/
theorem second_triple : H2 3 2 (X * (1 - X) : k[X]) X := by
  have nz : (X * (1 - X) : k[X]) ≠ 0 := mul_ne_zero X_ne_zero (one_sub_ne k)
  have free : Free 2 (X * (1 - X) : k[X]) 1 := by
    refine ⟨periodic_one k, by simp, fun y hy e => hy.1 ?_⟩
    rw [eval_mul, eval_X] at e
    have h : y = 1 := Units.ext (root_one ((mul_eq_zero.mp e).resolve_left y.ne_zero))
    rw [h]
    exact periodic_one k
  have mX : (X : k[X]).rootMultiplicity 1 = 0 := rootMultiplicity_eq_zero (by simp [IsRoot])
  have m : (X * (1 - X) : k[X]).rootMultiplicity 1 = 1 := by
    rw [rootMultiplicity_mul nz, mX, mult_one]
  exact ⟨⟨1, free, by rw [Units.val_one, m]; decide⟩, ⟨1, free, by rw [Units.val_one, m, mX]; decide⟩⟩

variable [IsAlgClosed k]

/-- (R1) and (R2) for the weights `1 - X`, `1`, `1`: the free simple root `1`. -/
theorem weights_test : H1 3 2 (fun _ : Unit => (1 - X : k[X])) ∧ H2 3 2 (1 - X : k[X]) 1 :=
  univ12 k (by decide)

theorem pair_and_log {A B D : k[X]} (an : A ≠ 0) (dn : D ≠ 0) (h : H2 3 2 A D) :
    (¬ ∃ u v : RatFunc k, sig 2 u - u = rf D / rf A ∧
      sig 2 v - (rf A) ^ (3 - 1) * v = rf B / rf A * (u - (sig 2 u) ^ 3)) ∧
    ∀ n : Fin 3, ¬ ∃ f : RatFunc k, ((2 : ℕ) : RatFunc k) * sig 2 f - f =
      rf (X * derivative A) / rf A + (n.val : RatFunc k) :=
  II175.h2 (l := 3) (q := 2) (by decide) (by decide) A B D an dn h

variable {k} in
omit [CharP k 3] [IsAlgClosed k] in
/-- A sum over a set of indices of a one-element type. -/
theorem sum_unit {M : Type} [AddCommMonoid M] {s : Finset Unit} {r : Unit → k} (h : ∃ g ∈ s, r g ≠ 0)
    (φ : Unit → M) : ∑ g ∈ s, φ g = φ () ∧ r () ≠ 0 := by
  obtain ⟨⟨⟩, hg, hr⟩ := h
  have hs : s = {()} := by
    ext a
    simpa using hg
  rw [hs, Finset.sum_singleton]
  exact ⟨rfl, hr⟩

omit [CharP k 3] [IsAlgClosed k] in
theorem exponent_facts : (∀ i, exponent i ≠ 3) ∧ (∀ i, exponent i ≤ 6) ∧ Function.Injective exponent := by
  decide

omit [CharP k 3] [IsAlgClosed k] in
theorem base_input (i : Unit) (g : Fin 4) (c : k) : rf (C c * red k (base.p i g)) /
    rf ((1 - X ^ (base.a i g)) ^ (base.b i g)) = rf (C c * X ^ exponent g) := by
  unfold base
  rw [input_term]
  simp

omit [CharP k 3] [IsAlgClosed k] in
theorem twoIndices_input (i : Bool) (g : Unit) (c : k) : rf (C c * red k (twoIndices.p i g)) /
    rf ((1 - X ^ (twoIndices.a i g)) ^ (twoIndices.b i g)) = rf (C c * X) := by
  unfold twoIndices
  rw [input_term]
  simp

omit [CharP k 3] [IsAlgClosed k] in
theorem dilated_input (i g : Unit) (c : k) : rf (C c * red k (dilated.p i g)) /
    rf ((1 - X ^ (dilated.a i g)) ^ (dilated.b i g)) = rf (C c * X ^ 3) := by
  unfold dilated
  rw [input_term]
  simp

omit [CharP k 3] [IsAlgClosed k] in
theorem dependent_input (i g : Unit) (c : k) : rf (C c * red k (dependent.p i g)) /
    rf ((1 - X ^ (dependent.a i g)) ^ (dependent.b i g)) =
      rf (C c * (X - X ^ 2 + X ^ 3 + 3 * X ^ 4 - X ^ 6)) := by
  unfold dependent
  rw [input_term]
  simp

/-- **The four inputs `z, z², z⁴, z⁶` pass the three tests.** -/
theorem base_tests : tests k base := by
  have rA (i) : red k (base.A i) = 1 - X := (red_A k _ _ _ _ _ i).trans (by simp)
  have rB (i) : red k (base.B i) = 1 := (red_B k _ _ _ _ _ i).trans (by simp)
  have rD (i) : red k (base.D i) = 1 := (red_D k _ _ _ _ _ i).trans (by simp)
  obtain ⟨f1, f2⟩ := weights_test k
  rw [tests_iff]
  refine ⟨fun i => ?_, h1 base ?_, fun i => ?_, ?_⟩
  · rw [rA, rB, rD]
    simpa using one_sub_ne k
  · simpa only [rA] using f1
  · rw [rA, rB, rD]
    exact pair_and_log k (one_sub_ne k) one_ne_zero f2
  · rintro i s r ⟨x, hx, hr⟩ ⟨f, h0, hf, e⟩
    obtain ⟨e3, e6, einj⟩ := exponent_facts
    have hs : ∑ g ∈ s, rf (C (r g) * red k (base.p i g)) / rf ((1 - X ^ (base.a i g)) ^ (base.b i g)) =
        rf (∑ g ∈ s, C (r g) * X ^ exponent g) := by
      rw [rf, map_sum]
      exact Finset.sum_congr rfl fun g _ => base_input k i g (r g)
    rw [hs, rA, rB] at e
    have h := no_cubic_term (natDegree_sum_le_of_forall_le s _ fun g _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (e6 g)) (by
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun g _ => by rw [coeff_C_mul_X_pow, ite_eq_right (e3 g).symm]) h0 hf e
    apply hr
    have h2 := congrArg (fun P : k[X] => P.coeff (exponent x)) h
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, einj.eq_iff, hx] using h2

/-- **Failure of (R1)** (Section 5.4): the divisors of the two short weights agree on the torus at the site `1`. The other
hypotheses hold. -/
theorem only_R1_fails : Standing k twoIndices ∧ ¬ TestOne k twoIndices ∧ TestTwo k twoIndices ∧
    TestThree k twoIndices := by
  have rA0 : red k (twoIndices.A false) = 1 - X := (red_A k _ _ _ _ _ false).trans (by simp)
  have rB0 : red k (twoIndices.B false) = 1 := (red_B k _ _ _ _ _ false).trans (by simp)
  have rD0 : red k (twoIndices.D false) = 1 := (red_D k _ _ _ _ _ false).trans (by simp)
  have rA1 : red k (twoIndices.A true) = X * (1 - X) := (red_A k _ _ _ _ _ true).trans (by simp)
  have rB1 : red k (twoIndices.B true) = X ^ 5 := (red_B k _ _ _ _ _ true).trans (by simp)
  have rD1 : red k (twoIndices.D true) = X := (red_D k _ _ _ _ _ true).trans (by simp)
  have an := one_sub_ne k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · rw [rA0, rB0, rD0]
      simpa using an
    · rw [rA1, rB1, rD1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero an) (pow_ne_zero 5 X_ne_zero)) X_ne_zero
  · intro h
    refine h.2 true 1 false 1 ⟨one_pos, by decide⟩ ⟨one_pos, by decide⟩ (by simp) 1 one_pos ⟨0, fun y => ?_⟩
    have hX : (X : k[X]).rootMultiplicity ((y : k) ^ 1) = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot])
    simp only [divA]
    rw [rA0, rA1, rootMultiplicity_mul (mul_ne_zero X_ne_zero an), hX]
    simp
  · rintro (_ | _)
    · rw [rA0, rB0, rD0]
      exact pair_and_log k an one_ne_zero (weights_test k).2
    · rw [rA1, rB1, rD1]
      exact pair_and_log k (mul_ne_zero X_ne_zero an) X_ne_zero (second_triple k)
  · rintro (_ | _) s r hr ⟨f, h0, hf, e⟩
    · obtain ⟨hs, nz⟩ := sum_unit hr (fun g => rf (C (r g) * red k (twoIndices.p false g)) /
        rf ((1 - X ^ (twoIndices.a false g)) ^ (twoIndices.b false g)))
      rw [hs, twoIndices_input, rA0, rB0] at e
      have h := no_cubic_term ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide))) (by simp) h0 hf e
      exact nz (by simpa using h)
    · obtain ⟨hs, nz⟩ := sum_unit hr (fun g => rf (C (r g) * red k (twoIndices.p true g)) /
        rf ((1 - X ^ (twoIndices.a true g)) ^ (twoIndices.b true g)))
      rw [hs, twoIndices_input, rA1, rB1] at e
      -- `T₂(f) = X⁻¹ T(X f)`
      obtain ⟨h0', hf'⟩ := regular_mul h0 (P := X) (by simp)
      have sX : sig 2 (rf X * f) = rf (X ^ 2) * sig 2 f := by
        rw [II254.sig (by decide), II254.sig (by decide), map_mul]
        congr 1
        rw [← II254.sig (by decide) (rf X), sig_poly, X_comp]
      have e' : rf X * f - rf (1 - X) * sig 2 (rf X * f) - rf 1 * (sig 2 (rf X * f)) ^ 3 =
          rf (C (r ()) * X ^ 2) := by
        rw [sX]
        simp only [rf, map_mul, map_pow, map_one] at e ⊢
        linear_combination (algebraMap k[X] (RatFunc k) X) * e
      have h := no_cubic_term ((natDegree_C_mul_X_pow_le _ _).trans (by decide))
        (by simp [coeff_X_pow]) h0' hf' e'
      exact nz (by simpa using h)

/-- **Failure of (R2)** (Section 5.4): for `Ā = 1 - X³` the logarithmic equation has the solution `f = 0` with `n = 0`.
The other hypotheses hold. -/
theorem only_R2_fails : Standing k dilated ∧ TestOne k dilated ∧ ¬ TestTwo k dilated ∧ TestThree k dilated := by
  have rA (i) : red k (dilated.A i) = 1 - X ^ 3 := (red_A k _ _ _ _ _ i).trans (by simp)
  have rB (i) : red k (dilated.B i) = 1 := (red_B k _ _ _ _ _ i).trans (by simp)
  have rD (i) : red k (dilated.D i) = 1 := (red_D k _ _ _ _ _ i).trans (by simp)
  have an : (1 - X ^ 3 : k[X]) ≠ 0 := by
    intro h
    simpa using congrArg (eval (0 : k)) h
  refine ⟨fun i => ?_, h1 dilated ?_, fun h => ?_, ?_⟩
  · rw [rA, rB, rD]
    simpa using an
  · simp only [rA]
    apply singleCycles (by decide) _ (fun _ => 1)
    intro _
    exact ⟨1, periodic_one k, by simp, orderOf_one, fun y _ hy => by
      rw [show y = 1 from Units.ext (root_cube hy), orderOf_one]⟩
  · refine (h ()).2 ⟨0, by decide⟩ ⟨0, ?_⟩
    have z : sig 2 (0 : RatFunc k) = 0 := by rw [II254.sig (by decide), map_zero]
    have d : derivative (1 - X ^ 3 : k[X]) = 0 := by
      have Z := three_eq_zero k
      simp only [derivative_sub, derivative_one, derivative_X_pow, zero_sub, Nat.cast_ofNat, map_ofNat,
        Nat.add_one_sub_one]
      linear_combination (-X ^ 2) * Z
    rw [z, rA, d]
    simp [rf]
  · rintro i s r hr ⟨f, h0, hf, e⟩
    obtain ⟨hs, nz⟩ := sum_unit hr (fun g => rf (C (r g) * red k (dilated.p i g)) /
      rf ((1 - X ^ (dilated.a i g)) ^ (dilated.b i g)))
    rw [hs, dilated_input, rA, rB] at e
    have dA : (1 - X ^ 3 : k[X]).natDegree < 4 := by
      refine lt_of_le_of_lt (natDegree_sub_le_of_le (m := 3) ?_ (natDegree_X_pow_le 3)) (by decide)
      rw [natDegree_one]
      decide
    obtain ⟨a, ha⟩ := rational_solution dA h0 hf ((natDegree_C_mul_X_pow_le _ _).trans (by decide)) e
    have h1 : C a * X ^ 1 - C a * X ^ 2 + C a * X ^ 5 - C (a ^ 3) * X ^ 6 = C (r ()) * X ^ 3 := by
      rw [← ha, map_pow]
      ring
    have c3 := congrArg (fun P : k[X] => P.coeff 3) h1
    simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow] at c3
    norm_num at c3
    exact nz c3.symm

/-- **Failure of (R3)** (Section 5.4): the reduction of `g = X - X² + X³ + 3X⁴ - X⁶` is `T(X)`. The other hypotheses
hold. -/
theorem only_R3_fails : Standing k dependent ∧ TestOne k dependent ∧ TestTwo k dependent ∧
    ¬ TestThree k dependent := by
  have rA (i) : red k (dependent.A i) = 1 - X := (red_A k _ _ _ _ _ i).trans (by simp)
  have rB (i) : red k (dependent.B i) = 1 := (red_B k _ _ _ _ _ i).trans (by simp)
  have rD (i) : red k (dependent.D i) = 1 := (red_D k _ _ _ _ _ i).trans (by simp)
  obtain ⟨f1, f2⟩ := weights_test k
  refine ⟨fun i => ?_, h1 dependent ?_, fun i => ?_, fun h => ?_⟩
  · rw [rA, rB, rD]
    simpa using one_sub_ne k
  · simpa only [rA] using f1
  · rw [rA, rB, rD]
    exact pair_and_log k (one_sub_ne k) one_ne_zero f2
  · refine h () {()} (fun _ => 1) ⟨(), Finset.mem_singleton_self _, one_ne_zero⟩ ⟨rf X, ?_, ?_, ?_⟩
    · rw [show (rf X : RatFunc k).denom = 1 from RatFunc.denom_algebraMap X, eval_one]
      exact one_ne_zero
    · rw [show (rf X : RatFunc k).num = X from RatFunc.num_algebraMap X, eval_X]
    · rw [Finset.sum_singleton, dependent_input, map_one, one_mul, rA, rB, sig_poly, X_comp]
      have h3 := congrArg (algebraMap k[X] (RatFunc k)) (three_eq_zero k)
      simp only [rf, map_sub, map_add, map_mul, map_pow, map_one, map_zero] at h3 ⊢
      linear_combination (-(algebraMap k[X] (RatFunc k) X) ^ 4) * h3

end Weights
end CandidateII.Joint.Failing
