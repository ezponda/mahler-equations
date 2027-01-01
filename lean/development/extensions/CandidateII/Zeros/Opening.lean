import CandidateII.Zeros.Residual
import CandidateII.Zeros.DeepIndependence

/-!
# The test on zeros of page 2 (Article II, label `main:zerotest`)

`A, B ∈ ℤ_(ℓ)[z]`, `Ā = 1 - z`, `B̄(1) ≠ 0`, and `F(z) = z/(1-z) + A(z) F(z^q) + B(z) F(z^{qℓ})`, `F(0) = 0`.
The following are equivalent.

(i) For every algebraic `α` with `0 < |α| < 1` the family `(θ^j F)(α^n)`, `j ≥ 0`, `n ≥ 1`, `(n,q) = 1`, is
    algebraically independent over `K = ℚ̄` (each point separately).
(ii) There is no pair `(β,k)`, `k ≥ 0`, `0 < |β| < 1`, with `A(β) = B(β^{ℓ^k}) = 0`.

The statement is an equivalence between two universal assertions. It is not pointwise: `failure_at_zero`
says that a pair `(β,k)` gives a dependence at `β`, and `CandidateII.Zeros.Regression` has an example with
a dependence at `1/3` and independence at `1/√3`.

* `openingData`: the data of Section 1.1 for this equation, with `D = 1` and any extra letters.
* `openingData_tests`: (R1)-(R3) (`CandidateII.Zeros.Residual`).
* `zero_test_series`: the equivalence for the power series solution over any algebraic closure of `ℚ` in `ℂ`.
* `zero_test`: the printed statement for the holomorphic solution.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II106 II107 II177 II195 II222 Filter
open CandidateII.Bridge (Disc fn Qbar CoprimeLabel)
open Metric (ball)

/-! ### The data -/

section Data
variable {ℓ : ℕ}

theorem good_one : good ℓ 1 := by simpa [liftInt] using II177.integral ℓ 1

theorem good_X : good ℓ Polynomial.X := by simpa [liftInt] using II177.integral ℓ Polynomial.X

/-- The conditions on the extra letters `d ∈ I` and their weights `P_d`. -/
def ExtraOk (ℓ q : ℕ) (extra : Finset ℕ) (P : ℕ → Polynomial ℚ) : Prop :=
  ∀ d ∈ extra, 1 < d ∧ Nat.Coprime d (q * ℓ) ∧ good ℓ (P d)

/-- No extra letters. -/
theorem noExtra {ℓ q : ℕ} : ExtraOk ℓ q ∅ 0 := by simp [ExtraOk]

/-- The data of Section 1.1 for `F = z/(1-z) + A F(z^q) + B F(z^{qℓ}) + ℓ ∑_{d ∈ I} P_d F(z^{qd})`, with
`D = 1`. -/
def openingData {q : ℕ} {A B : Polynomial ℚ} (hA : good ℓ A) (hB : good ℓ B) {extra : Finset ℕ}
    {P : ℕ → Polynomial ℚ} (hP : ExtraOk ℓ q extra P) : Data ℓ q Unit (fun _ => Unit) where
  A _ := A
  B _ := B
  D _ := 1
  more _ := extra
  P _ := P
  p _ _ := Polynomial.X
  a _ _ := 1
  b _ _ := 1
  ok _ := ⟨hA, hB, good_one, hP, fun _ => ⟨good_X, by simp, one_pos, one_pos⟩⟩

variable [Fact ℓ.Prime]

/-- Reduction to an extension of `𝔽_ℓ` is the reduction to `𝔽_ℓ` followed by the inclusion. -/
theorem red_map (C : Type) [Field C] [Algebra (ZMod ℓ) C] (p : Polynomial ℚ) :
    red C p = (red (ZMod ℓ) p).map (algebraMap (ZMod ℓ) C) := by
  simp only [red, Polynomial.map_sum, Polynomial.map_monomial, map_div₀, map_intCast, map_natCast]

theorem red_one (C : Type) [Field C] : red C 1 = 1 := by
  simpa [liftInt] using II177.reduce C 1

/-- (R1)-(R3) for the data above, for any extra letters, when `Ā = 1 - z` and `B̄(1) ≠ 0`. -/
theorem openingData_tests {q : ℕ} (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) {A B : Polynomial ℚ}
    (hA : good ℓ A) (hB : good ℓ B) {extra : Finset ℕ} {P : ℕ → Polynomial ℚ}
    (hP : ExtraOk ℓ q extra P) (redA : red (ZMod ℓ) A = 1 - Polynomial.X)
    (redB : (red (ZMod ℓ) B).eval 1 ≠ 0) :
    tests (AlgebraicClosure (ZMod ℓ)) (openingData hA hB hP) := by
  refine tests_simple_point hq hqℓ _ ?_ ?_ (red_one _) (II177.redX _) rfl rfl
  · change red (AlgebraicClosure (ZMod ℓ)) A = _
    rw [red_map (ℓ := ℓ), redA]
    simp
  · change (red (AlgebraicClosure (ZMod ℓ)) B).eval 1 ≠ 0
    rw [red_map (ℓ := ℓ), Polynomial.eval_one_map]
    exact (map_ne_zero_iff _ (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))).injective).mpr redB

variable {K : Type} [Field K] [CharZero K] {q : ℕ} {A B : Polynomial ℚ} (hA : good ℓ A) (hB : good ℓ B)
  {extra : Finset ℕ} {P : ℕ → Polynomial ℚ} (hP : ExtraOk ℓ q extra P)

omit [Fact ℓ.Prime] in
theorem opening_weight_one :
    weight (openingData hA hB hP) () ((1, 0) : K × K) 1 = liftP K A := by
  simp [weight, openingData]

theorem opening_weight_long :
    weight (openingData hA hB hP) () ((1, 0) : K × K) ℓ = liftP K B := by
  simp [weight, openingData, (Fact.out : ℓ.Prime).ne_one]

omit [CharZero K] in
/-- The node `(v,w) = (1,0)` is permitted for every embedding. -/
theorem node_permitted (j : K →+* PadicAlgCl ℓ) :
    ‖j ((1, 0) : K × K).1‖ = 1 ∧ ‖j ((1, 0) : K × K).2‖ < 1 := by simp

end Data

/-! ### Euler derivatives of a function -/

/-- `θF = z F'(z)` for a function of a complex variable. -/
def eulerDeriv (F : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv F z

section Euler
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]

theorem disc_theta {f : PowerSeries K} (hf : Disc f) : Disc (theta f) := by
  intro z hz
  have h : conv z ((Polynomial.X : Polynomial K).toPowerSeries * PowerSeries.derivative f) :=
    (conv.poly _).mul (Bridge.disc_derivative hf z hz)
  rwa [Polynomial.coe_X] at h

theorem disc_theta_iterate {f : PowerSeries K} (hf : Disc f) (j : ℕ) : Disc (theta^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact disc_theta ih

theorem fn_theta {f : PowerSeries K} (hf : Disc f) {z : ℂ} (hz : ‖z‖ < 1) :
    fn (theta f) z = z * deriv (fn f) z := by
  have h1 := Bridge.atVal_aeval z (Polynomial.X : Polynomial K)
  rw [Polynomial.coe_X, Polynomial.aeval_X] at h1
  have h2 : atVal z (PowerSeries.derivative f) (deriv (fn f) z) :=
    ⟨Bridge.disc_derivative hf z hz, (Bridge.deriv_fn hf hz).symm⟩
  exact (h1.mul h2).2

/-- On the disc the `j`-th Euler derivative of a function that is the sum of `f` is the sum of `θ^j f`. -/
theorem euler_iterate {f : PowerSeries K} (hf : Disc f) {F : ℂ → ℂ} (h : Set.EqOn F (fn f) (ball 0 1))
    (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : eulerDeriv^[j] F z = fn (theta^[j] f) z := by
  induction j generalizing z with
  | zero => exact h (by simpa using hz)
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fn_theta (disc_theta_iterate hf j) hz,
      eulerDeriv]
    congr 1
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) 1 by simpa using hz)] with w hw
    exact ih (by simpa using hw)

end Euler

/-! ### The equivalence -/

section Series
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ]
  {q ℓ : ℕ} [Fact ℓ.Prime]

omit [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] in
theorem eval_liftP (y : K) (p : Polynomial ℚ) :
    algebraMap K ℂ ((liftP K p).eval y) = Polynomial.aeval (algebraMap K ℂ y) p := by
  rw [liftP, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply]

omit [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ] in
/-- The solution over `K` as a solution of the general equation (1.2), without extra letters. -/
theorem exists_germ (hq : 2 ≤ q) {A B : Polynomial ℚ} (hA : good ℓ A) (hB : good ℓ B)
    {f : PowerSeries K} (hf : scalar q ℓ 1 hq (liftP K A) (liftP K B) f) :
    ∃ G : Germ K, solves (openingData (q := q) hA hB noExtra) ()
      ((1, 0) : K × K) () G ∧ hassePair 0 0 G = f := by
  obtain ⟨G, hG, -⟩ := II107.unique (openingData (q := q) hA hB noExtra) ()
    ((1, 0) : K × K) () hq
  refine ⟨G, hG, ?_⟩
  have h := II177.ofSolves (openingData (q := q) hA hB noExtra) () () (1, 0) hq rfl rfl rfl G hG
  rw [opening_weight_one, opening_weight_long] at h
  exact scalar_unique _ _ _ hq _ _ _ _ h hf

/-- **A forbidden pair gives a failure at `β` itself** (page 2, last sentence of the proof), for the power
series solution. Uses: OpenAI library. -/
theorem failure_at_zero_series (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) {A B : Polynomial ℚ}
    (hA : good ℓ A) (hB : good ℓ B) (redA : red (ZMod ℓ) A = 1 - Polynomial.X)
    (redB : (red (ZMod ℓ) B).eval 1 ≠ 0)
    {f : PowerSeries K} (hf : scalar q ℓ 1 hq (liftP K A) (liftP K B) f)
    {β : K} (hβ : disk β) {k : ℕ} (h1 : (liftP K A).eval β = 0) (h2 : (liftP K B).eval (β ^ (ℓ ^ k)) = 0) :
    ¬ AlgebraicIndependent K (fun z : Obs q => jets f (β ^ z.1.val) z.2) := by
  obtain ⟨j⟩ := Mixed.exists_embedding (K := K) ℓ
  obtain ⟨G, hG, rfl⟩ := exists_germ hq hA hB hf
  exact dependent_of_pair hq hqℓ (openingData hA hB noExtra) (openingData_tests hq hqℓ hA hB noExtra redA redB) j () (1, 0)
    (node_permitted j) () hG rfl β hβ k (by rwa [opening_weight_one]) (by rwa [opening_weight_long])

/-- **The test on zeros** for the power series solution over an algebraic closure `K` of `ℚ` with a map to
`ℂ`. Uses: OpenAI library. -/
theorem zero_test_series (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ) {A B : Polynomial ℚ}
    (hA : good ℓ A) (hB : good ℓ B) (redA : red (ZMod ℓ) A = 1 - Polynomial.X)
    (redB : (red (ZMod ℓ) B).eval 1 ≠ 0)
    {f : PowerSeries K} (hf : scalar q ℓ 1 hq (liftP K A) (liftP K B) f) :
    (∀ α : K, disk α → AlgebraicIndependent K (fun z : Obs q => jets f (α ^ z.1.val) z.2)) ↔
      ¬ ∃ (β : K) (k : ℕ), disk β ∧ (liftP K A).eval β = 0 ∧ (liftP K B).eval (β ^ (ℓ ^ k)) = 0 := by
  constructor
  · rintro h ⟨β, k, hβ, h1, h2⟩
    exact failure_at_zero_series hq hqℓ hA hB redA redB hf hβ h1 h2 (h β hβ)
  · intro h α hα
    obtain ⟨j⟩ := Mixed.exists_embedding (K := K) ℓ
    obtain ⟨G, hG, rfl⟩ := exists_germ hq hA hB hf
    refine independent_of_no_pair hq hqℓ (openingData hA hB noExtra) (openingData_tests hq hqℓ hA hB noExtra redA redB) j () (1, 0)
      (node_permitted j) () hG (fun β hβ k h1 h2 => h ⟨β, k, hβ, ?_, ?_⟩) α hα
    · rwa [opening_weight_one] at h1
    · rwa [opening_weight_long] at h2

end Series

/-! ### The printed statement -/

section Printed
variable {q ℓ : ℕ}

/-- The formal solution of the equation exists. -/
theorem exists_scalar [Fact ℓ.Prime] {K : Type} [Field K] [CharZero K] (hq : 2 ≤ q) {A B : Polynomial ℚ}
    (hA : good ℓ A) (hB : good ℓ B) :
    ∃ f : PowerSeries K, scalar q ℓ 1 hq (liftP K A) (liftP K B) f := by
  have h := (II177.unique (openingData (q := q) hA hB noExtra) () ()
    ((1, 0) : K × K) hq rfl rfl rfl).exists
  rwa [opening_weight_one, opening_weight_long] at h

/-- The formal solution converges on the disc. -/
theorem disc_scalar [Fact ℓ.Prime] {K : Type} [Field K] [CharZero K] [Algebra K ℂ] (hq : 2 ≤ q)
    {A B : Polynomial ℚ} (hA : good ℓ A) (hB : good ℓ B) {f : PowerSeries K}
    (hf : scalar q ℓ 1 hq (liftP K A) (liftP K B) f) : Disc f := by
  refine Bridge.disc_of_data (openingData (q := q) hA hB noExtra) hq () ()
    (1, 0) rfl rfl rfl ?_
  rw [opening_weight_one, opening_weight_long]
  exact hf

/-- `F` is the solution of the opening equation: holomorphic on the open unit disc, `F(0) = 0` and
`F(z) = z/(1-z) + A(z) F(z^q) + B(z) F(z^{qℓ})` there. -/
structure IsSolution (q ℓ : ℕ) (A B : Polynomial ℚ) (F : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ F (ball 0 1)
  zero : F 0 = 0
  equation : ∀ z : ℂ, ‖z‖ < 1 →
    F z = z / (1 - z) + Polynomial.aeval z A * F (z ^ q) + Polynomial.aeval z B * F (z ^ (q * ℓ))

/-- The solution exists. -/
theorem exists_solution (hℓ : ℓ.Prime) (hq : 2 ≤ q) {A B : Polynomial ℚ} (hA : good ℓ A) (hB : good ℓ B) :
    ∃ F : ℂ → ℂ, IsSolution q ℓ A B F := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨f, hf⟩ := exists_scalar (K := Qbar) hq hA hB
  have hd := disc_scalar hq hA hB hf
  refine ⟨fn f, Bridge.differentiableOn_fn hd, by rw [Bridge.fn_zero, hf.1, map_zero], fun z hz => ?_⟩
  rw [Bridge.fn_equation hf hd hz, liftP, liftP, Polynomial.aeval_map_algebraMap,
    Polynomial.aeval_map_algebraMap, pow_one, add_assoc]

/-- A holomorphic solution is the sum of the formal one. -/
theorem solution_eq_fn [Fact ℓ.Prime] (hq : 2 ≤ q) {A B : Polynomial ℚ} (hA : good ℓ A) (hB : good ℓ B)
    {F : ℂ → ℂ} (hF : IsSolution q ℓ A B F) {f : PowerSeries Qbar}
    (hf : scalar q ℓ 1 hq (liftP Qbar A) (liftP Qbar B) f) : Set.EqOn F (fn f) (ball 0 1) :=
  Bridge.eqOn_fn hf (disc_scalar hq hA hB hf) hF.holomorphic hF.zero (fun z hz => by
    rw [hF.equation z hz, liftP, liftP, Polynomial.aeval_map_algebraMap, Polynomial.aeval_map_algebraMap,
      pow_one, add_assoc])

/-- **The solution is unique**: two solutions agree on the open unit disc. So `IsSolution` is satisfied by exactly one
function on the disc. -/
theorem solution_unique (hℓ : ℓ.Prime) (hq : 2 ≤ q) {A B : Polynomial ℚ} (hA : good ℓ A) (hB : good ℓ B)
    {F G : ℂ → ℂ} (hF : IsSolution q ℓ A B F) (hG : IsSolution q ℓ A B G) : Set.EqOn F G (ball 0 1) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨f, hf⟩ := exists_scalar (K := Qbar) hq hA hB
  exact (solution_eq_fn hq hA hB hF hf).trans (solution_eq_fn hq hA hB hG hf).symm

/-- The labelled Euler derivatives of the solution at `α` and those of the formal solution. -/
theorem family_iff [Fact ℓ.Prime] (hq : 2 ≤ q) {A B : Polynomial ℚ} (hA : good ℓ A) (hB : good ℓ B)
    {F : ℂ → ℂ} (hF : IsSolution q ℓ A B F) {f : PowerSeries Qbar}
    (hf : scalar q ℓ 1 hq (liftP Qbar A) (liftP Qbar B) f) (a : Qbar) (ha : disk a) :
    AlgebraicIndependent Qbar (fun u : ℕ × CoprimeLabel q => eulerDeriv^[u.1] F ((a : ℂ) ^ u.2.val)) ↔
      AlgebraicIndependent Qbar (fun z : Obs q => jets f (a ^ z.1.val) z.2) := by
  rw [← algebraicIndependent_equiv (Equiv.prodComm (CoprimeLabel q) ℕ)]
  suffices h : (fun u : ℕ × CoprimeLabel q => eulerDeriv^[u.1] F ((a : ℂ) ^ u.2.val)) ∘
      (Equiv.prodComm (CoprimeLabel q) ℕ) = fun z : Obs q => jets f (a ^ z.1.val) z.2 by rw [h]
  funext u
  change eulerDeriv^[u.2] F ((a : ℂ) ^ u.1.val) = _
  rw [euler_iterate (disc_scalar hq hA hB hf) (solution_eq_fn hq hA hB hF hf) u.2
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha.2 u.1.property.1.ne')]
  simp only [jets, ev, fn, II107.term, map_pow]
  rfl

/-- A zero of `A` in `ℂ` is algebraic, since `Ā = 1 - z` gives `A ≠ 0`. -/
theorem isAlgebraic_of_zero [Fact ℓ.Prime] {A : Polynomial ℚ} (redA : red (ZMod ℓ) A = 1 - Polynomial.X)
    {β : ℂ} (h : Polynomial.aeval β A = 0) : IsAlgebraic ℚ β := by
  refine ⟨A, ?_, h⟩
  rintro rfl
  have h0 : red (ZMod ℓ) (0 : Polynomial ℚ) = 0 := by simp [red]
  rw [h0] at redA
  simpa using congrArg (Polynomial.eval 0) redA

/-- **A forbidden pair gives a failure at `β` itself**: if `0 < |β| < 1` and `A(β) = B(β^{ℓ^k}) = 0`, then the
labelled Euler derivatives at the single point `β` are algebraically dependent.

Uses: OpenAI library (through Theorem A.1). -/
theorem failure_at_zero [Fact ℓ.Prime] (hq : 2 ≤ q) (hqℓ : ¬ ℓ ∣ q) {A B : Polynomial ℚ}
    (hA : good ℓ A) (hB : good ℓ B) (redA : red (ZMod ℓ) A = 1 - Polynomial.X)
    (redB : (red (ZMod ℓ) B).eval 1 ≠ 0) {F : ℂ → ℂ} (hF : IsSolution q ℓ A B F)
    {β : ℂ} (h0 : 0 < ‖β‖) (h1 : ‖β‖ < 1) {k : ℕ} (zA : Polynomial.aeval β A = 0)
    (zB : Polynomial.aeval (β ^ (ℓ ^ k)) B = 0) :
    ¬ AlgebraicIndependent Qbar
      (fun u : ℕ × {n : ℕ // 0 < n ∧ Nat.Coprime n q} => eulerDeriv^[u.1] F (β ^ u.2.val)) := by
  have cop : Nat.Coprime q ℓ := ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hqℓ).symm
  obtain ⟨f, hf⟩ := exists_scalar (K := Qbar) hq hA hB
  let b : Qbar := ⟨β, mem_algebraicClosure_iff.mpr (isAlgebraic_of_zero redA zA)⟩
  have hb : disk b := ⟨h0, h1⟩
  have inj := (algebraMap Qbar ℂ).injective
  have key := (family_iff hq hA hB hF hf b hb).not.mpr
    (failure_at_zero_series hq cop hA hB redA redB hf hb (k := k)
      (inj (by rw [eval_liftP, map_zero]; exact zA))
      (inj (by rw [eval_liftP, map_zero, map_pow]; exact zB)))
  exact key

/-- **Two substitutions and a test on zeros** (Article II, page 2, label `main:zerotest`).

`q ≥ 2`, `ℓ` is a prime not dividing `q`, `A, B` have coefficients in `ℤ_(ℓ)`, `Ā = 1 - z`, `B̄(1) ≠ 0` and `F` is
the solution of `F(z) = z/(1-z) + A(z) F(z^q) + B(z) F(z^{qℓ})`, `F(0) = 0`. Then (i) and (ii) are equivalent.

(i) For every algebraic `α` with `0 < |α| < 1` the family `(θ^j F)(α^n)`, `j ≥ 0`, `n ≥ 1`, `(n,q) = 1`, is
algebraically independent over `ℚ̄`. Each point is considered separately.

(ii) There is no pair `(β,k)`, `β ∈ ℂ`, `k ≥ 0`, with `0 < |β| < 1` and `A(β) = B(β^{ℓ^k}) = 0`.

Uses: OpenAI library (through Theorem A.1).
Difference: none in the assertion. `good ℓ A` says that the denominators of the coefficients of `A` are prime to
`ℓ`, `red (ZMod ℓ) A` is the reduction of `A`, `eulerDeriv F z = z F'(z)`, and the solution `F` is taken as a
holomorphic function on the open unit disc (`IsSolution`); it exists (`exists_solution`) and is unique there
(`solution_unique`). -/
theorem zero_test [Fact ℓ.Prime] (hq : 2 ≤ q) (hqℓ : ¬ ℓ ∣ q) {A B : Polynomial ℚ}
    (hA : good ℓ A) (hB : good ℓ B) (redA : red (ZMod ℓ) A = 1 - Polynomial.X)
    (redB : (red (ZMod ℓ) B).eval 1 ≠ 0) {F : ℂ → ℂ} (hF : IsSolution q ℓ A B F) :
    (∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 → AlgebraicIndependent Qbar
      (fun u : ℕ × {n : ℕ // 0 < n ∧ Nat.Coprime n q} => eulerDeriv^[u.1] F (α ^ u.2.val))) ↔
    ¬ ∃ (β : ℂ) (k : ℕ), 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ Polynomial.aeval β A = 0 ∧
      Polynomial.aeval (β ^ (ℓ ^ k)) B = 0 := by
  constructor
  · rintro h ⟨β, k, h0, h1, zA, zB⟩
    exact failure_at_zero hq hqℓ hA hB redA redB hF h0 h1 zA zB
      (h β (isAlgebraic_of_zero redA zA) h0 h1)
  · intro h α alg h0 h1
    have cop : Nat.Coprime q ℓ := ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hqℓ).symm
    obtain ⟨f, hf⟩ := exists_scalar (K := Qbar) hq hA hB
    let a : Qbar := ⟨α, mem_algebraicClosure_iff.mpr alg⟩
    have ha : disk a := ⟨h0, h1⟩
    refine (family_iff hq hA hB hF hf a ha).mpr
      ((zero_test_series hq cop hA hB redA redB hf).mpr ?_ a ha)
    rintro ⟨β, k, hβ, zA, zB⟩
    refine h ⟨algebraMap Qbar ℂ β, k, hβ.1, hβ.2, ?_, ?_⟩
    · rw [← eval_liftP, zA, map_zero]
    · rw [← map_pow, ← eval_liftP, zB, map_zero]

end Printed

end CandidateII.Zeros
