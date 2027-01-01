import CandidateII.Mixed.Constants56
import CandidateII.Bridge.Twin

/-!
# Tests of the statement of Theorem 5.6 (mixed weights)

`CandidateII.Mixed.Theorem56`, proved at every place by `mixed_weights_complex` and
`mixed_weights_finite`, has two label conventions: on the constant side of (ii) the exponents `n`
need only satisfy `q ∤ n`, on the variable side they are prime to `q`; in (i) every exponent `n ≥ 1`
is allowed on the constant side. The tests below fix these conventions at `q = 4`, `n = 2`, and
check the degenerate cases and the hypotheses that the theorem does and does not have.

* `two_is_constant_label`, `two_is_not_variable_label`: `q = 4`, `n = 2`.
* `value_at_two`: for `q = 4`, `ℓ = 3`, the numbers `W(α)` and `W(α^2)` are independent.
* `same_reduction`: two different operators with the same reduction modulo `ℓ` are allowed.
* `equal_operators`: for two equal operators the conclusion of (ii) fails; so "distinct" is needed.
* `relation_at_multiples_of_q`: with exponents divisible by `q` the conclusion of (ii) fails.
* `no_constant_equation`, `no_variable_equation`: the two empty cases of (ii).
* `every_exponent_in_i`: (i) at the exponents `n = 4` and `n = 8` for `q = 4`.
* `constant_series_summable`: the values are sums of convergent series at every place.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint

open MvPolynomial II106 CandidateII.Mixed

section Labels

/-- `2` is a label of the constant side of (ii) for `q = 4`. -/
theorem two_is_constant_label : ∃ n : Label 4, n.val = 2 := ⟨⟨2, by norm_num, by norm_num⟩, rfl⟩

/-- No observation of the variable side has label `2` for `q = 4`. -/
theorem two_is_not_variable_label {K I : Type} (G : I → Type) (N : I → Set (K × K)) :
    ¬ ∃ z : Index 4 G N, z.val.2.2.1 = 2 := by
  rintro ⟨⟨⟨b, g, n, j, r, s⟩, h1, h2⟩, h3⟩
  change n = 2 at h3
  have h2' : Nat.Coprime n 4 := h2
  rw [h3] at h2'
  exact absurd h2' (by decide)

/-- A label of the variable side is a label of the constant side. -/
theorem variable_label_is_constant_label {q n : ℕ} (hq : 2 ≤ q) (h : 0 < n ∧ Nat.Coprime n q) :
    0 < n ∧ ¬ q ∣ n :=
  ⟨h.1, fun hd => by
    have h1 := Nat.dvd_gcd hd dvd_rfl
    rw [h.2] at h1
    have h2 := Nat.dvd_one.mp h1
    omega⟩

/-- The two label conventions agree exactly when `q` is prime. -/
theorem labels_agree_iff {q : ℕ} (hq : 2 ≤ q) :
    (∀ n, (0 < n ∧ ¬ q ∣ n) ↔ (0 < n ∧ Nat.Coprime n q)) ↔ q.Prime := by
  constructor
  · intro h
    by_contra hp
    have h1 := Nat.minFac_dvd q
    have h2 : (Nat.minFac q).Prime := Nat.minFac_prime (by omega)
    have h3 : q.minFac < q := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun e => hp (e ▸ h2)
    have h4 := ((h q.minFac).mp ⟨h2.pos, fun hd => absurd (Nat.le_of_dvd h2.pos hd) (by omega)⟩).2
    have h5 := Nat.dvd_gcd dvd_rfl h1
    rw [h4] at h5
    exact h2.one_lt.ne' (Nat.dvd_one.mp h5)
  · intro hp n
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]

end Labels

/-- The constant equation `W = z/(1-z) + a W(z^q) + W(z^(3q))`, `a` an integer prime to `3`,
`q` prime to `3`. -/
def simpleEq (q : ℕ) (a : ℕ) (ha : Nat.Coprime a 3) : ConstEq 3 q where
  a := a
  b := 1
  I := ∅
  c := fun _ => 0
  unit_a := by simpa using ha
  unit_b := by norm_num
  letters := by simp
  integral := by simp

theorem simpleEq_symbol (q a : ℕ) (ha : Nat.Coprime a 3) :
    (simpleEq q a ha).symbol = Finsupp.single 1 (a : ℚ) + Finsupp.single 3 1 := by
  simp [ConstEq.symbol, simpleEq]

theorem simpleEq_injective (q : ℕ) {a b : ℕ} {ha : Nat.Coprime a 3} {hb : Nat.Coprime b 3}
    (h : (simpleEq q a ha).symbol = (simpleEq q b hb).symbol) : a = b := by
  rw [simpleEq_symbol, simpleEq_symbol] at h
  have := DFunLike.congr_fun h 1
  simpa using this

section Values
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ]
  (α : K) (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)

include ha hz in
/-- **Test `q = 4`, `n = 2` on the constant side.** For `W = z/(1-z) + W(z^4) + W(z^12)` the numbers
`W(α)` and `W(α^2)` are algebraically independent. Uses: OpenAI library. -/
theorem value_at_two : AlgebraicIndependent K
    (fun i : Fin 2 => ev (W 4 (simpleEq 4 1 (by norm_num)).symbol : ArithmeticFunction K)
      (algebraMap K ℂ α ^ (i.val + 1))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := (constants_complex (r := 1) (fun _ => simpleEq 4 1 (by norm_num)) (by norm_num)
    (by norm_num) α ha hz).2 (fun _ _ _ => Subsingleton.elim _ _)
  refine h.comp (fun i : Fin 2 => ((0 : Fin 1), (⟨i.val + 1, by omega, by omega⟩ : Label 4))) ?_
  intro i k hik
  have := congrArg (fun x : Fin 1 × Label 4 => x.2.val) hik
  exact Fin.ext (by simpa using this)

include ha hz in
/-- **Test: different operators with the same reduction.** `S = 1 + V_3` and `S' = 4 + V_3` have the
same reduction modulo `3`; for `q = 4` the numbers `W(α^n), W'(α^n)`, `4 ∤ n`, are independent.
Uses: OpenAI library. -/
theorem same_reduction : AlgebraicIndependent K (fun x : Fin 2 × Label 4 =>
    ev (W 4 (![simpleEq 4 1 (by norm_num), simpleEq 4 4 (by norm_num)] x.1).symbol :
      ArithmeticFunction K) (algebraMap K ℂ α ^ x.2.val)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine (constants_complex (r := 2) ![simpleEq 4 1 (by norm_num), simpleEq 4 4 (by norm_num)]
    (by norm_num) (by norm_num) α ha hz).2 ?_
  intro i k hik
  fin_cases i <;> fin_cases k
  · rfl
  · exact absurd (simpleEq_injective 4 (ha := by norm_num) (hb := by norm_num) hik) (by norm_num)
  · exact absurd (simpleEq_injective 4 (ha := by norm_num) (hb := by norm_num) hik) (by norm_num)
  · rfl

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] in
/-- **Test: the operators in (ii) must be distinct.** For two equal operators the family of (ii) is
algebraically dependent. -/
theorem equal_operators {l q : ℕ} (hq : 2 ≤ q) (S : Fin 2 → ConstEq l q) (h : S 0 = S 1) :
    ¬ AlgebraicIndependent K (fun x : Fin 2 × Label q =>
      ev (W q (S x.1).symbol : ArithmeticFunction K) (algebraMap K ℂ α ^ x.2.val)) := by
  intro H
  let n : Label q := ⟨1, one_pos, fun hd => by have := Nat.dvd_one.mp hd; omega⟩
  have := H.injective (a₁ := ((0 : Fin 2), n)) (a₂ := ((1 : Fin 2), n)) (by simp only [h])
  have h1 : (0 : Fin 2) = 1 := congrArg Prod.fst this
  exact absurd h1 (by decide)

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ] in
/-- The coefficients of a polynomial of degree at most one that vanishes identically. -/
theorem linear_zero {R ι : Type} [CommRing R] [Fintype ι] {c₀ : R} {c : ι → R}
    (h : (C c₀ + ∑ k, C (c k) * X k : MvPolynomial ι R) = 0) : c₀ = 0 ∧ ∀ i, c i = 0 := by
  classical
  have h0 : c₀ = 0 := by
    have h1 := congrArg (eval (fun _ => (0 : R))) h
    simpa using h1
  refine ⟨h0, fun i => ?_⟩
  have h1 := congrArg (eval (Pi.single i (1 : R))) h
  simpa [h0, Pi.single_apply] using h1

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] in
/-- A linear relation with a nonzero coefficient excludes independence. -/
theorem not_independent_of_linear {ι : Type} [Fintype ι] (x : ι → ℂ) (c₀ : K) (c : ι → K) (i : ι)
    (hc : c i ≠ 0) (h : algebraMap K ℂ c₀ + ∑ k, algebraMap K ℂ (c k) * x k = 0) :
    ¬ AlgebraicIndependent K x := by
  intro H
  have hP : (C c₀ + ∑ k, C (c k) * X k : MvPolynomial ι K) = 0 := by
    apply H
    rw [map_zero, map_add, map_sum]
    simpa only [map_mul, aeval_X, algHom_C] using h
  exact hc ((linear_zero hP).2 i)

include hz in
omit [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] in
/-- **Test: exponents divisible by `q` must be excluded in (ii).** For `W = z/(1-z) + W(z^4) + W(z^12)`
the numbers `W(α), W(α^4), W(α^12)` are linearly dependent with `1` over `K`. -/
theorem relation_at_multiples_of_q : ¬ AlgebraicIndependent K
    (fun i : Fin 3 => ev (W 4 (simpleEq 4 1 (by norm_num)).symbol : ArithmeticFunction K)
      (algebraMap K ℂ α ^ (![1, 4, 12] i))) := by
  have hne : (1 : ℂ) - algebraMap K ℂ α ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hz
    exact lt_irrefl _ hz
  have e := ev_sol (K := K) (Ω := ℂ) (q := 4) (by norm_num) (simpleEq 4 1 (by norm_num)).symbol
    polyBounded_theta hz
  have hs : (simpleEq 4 1 (by norm_num)).symbol.support.erase 0 = {1, 3} := by
    rw [simpleEq_symbol]
    ext d
    simp only [Finset.mem_erase, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      by_contra hd
      rw [not_or] at hd
      exact h (by rw [ite_eq_right (Ne.symm hd.1), ite_eq_right (Ne.symm hd.2), add_zero])
    · rintro (rfl | rfl) <;> norm_num
  rw [hs, Finset.sum_pair (by norm_num), algebraMap_op _ one_ne_zero, algebraMap_op _ three_ne_zero,
    simpleEq_symbol, ev_theta hz] at e
  refine not_independent_of_linear _ (-(α / (1 - α))) ![1, -1, -1] 0 one_ne_zero ?_
  rw [Fin.sum_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_neg, map_div₀, map_sub, map_one, pow_one, simpleEq_symbol] at e ⊢
  norm_num at e ⊢
  rw [W, e]
  ring

end Values

section Empty
variable {l q : ℕ} [Fact l.Prime] {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [IsAlgClosed K] [Algebra K ℂ]
variable {I : Type} {G : I → Type} [∀ i, Nonempty (G i)] {L C : Type} [NormedField L]
  [NormedAlgebra ℚ_[l] L] [IsAlgClosure ℚ_[l] L] [Field C] [IsAlgClosed C] [CharP C l]
  [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]

/-- **No constant equation.** For `r = 0` part (ii) is the independence assertion of the Main
Theorem: all observations of the variable equations are independent under the pivot condition.
Uses: OpenAI library. -/
theorem no_constant_equation (t : Data l q I G) (N : I → Set (K × K)) (j : K →+* L) (α : K)
    (hq : 2 ≤ q) (hql : Nat.Coprime q l) (test : tests C t) (ha : 0 < ‖algebraMap K ℂ α‖)
    (hz : ‖algebraMap K ℂ α‖ < 1) (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (piv : ∀ b, pivot t N α 0 b) :
    AlgebraicIndependent K (II181.valAt (q := q) N ℂ α F 0) := by
  have h := ((mixed_weights_complex (C := C) t N j α hq hql test ha hz nodes F sol 0
    (fun i => i.elim0)).2 (fun i => i.elim0)).2 piv
  exact h.comp Sum.inr Sum.inr_injective

omit [∀ i, Nonempty (G i)] in
/-- **No variable equation.** With no variable equation both parts hold for the constant equations
alone, with no residual hypothesis. Uses: OpenAI library. -/
theorem no_variable_equation (α : K) (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1) (r : ℕ) (S : Fin r → ConstEq l q)
    (inj : Function.Injective (fun i => (S i).symbol)) :
    AlgebraicIndependent K (fun x : Fin r × Label q =>
      ev (W q (S x.1).symbol : ArithmeticFunction K) (algebraMap K ℂ α ^ x.2.val)) :=
  (constants_complex S hq hql α ha hz).2 inj

end Empty

section PartOne
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ]
variable {I : Type} {G : I → Type} [∀ i, Nonempty (G i)] {L C : Type} [NormedField L]
  [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] L] [IsAlgClosure ℚ_[3] L] [Field C] [IsAlgClosed C]
  [CharP C 3] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]

/-- **Test of (i): exponents divisible by `q`, equal operators.** For `q = 4` the list
`u = (W(α), W(α^4), W(α^8), W(α))` is allowed in (i), with a repeated operator and a repeated entry:
its ideal and that of any list `u'` of the rank assertion generate the ideal of the joint list. No
pivot condition is assumed. Uses: OpenAI library. -/
theorem every_exponent_in_i (t : Data 3 4 I G) (N : I → Set (K × K)) (j : K →+* L) (α : K)
    (test : tests C t) (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m' : ℕ) (z : Fin m' → Index 4 G N) (level : Fin m' → ℕ) :
    let u : Fin 4 → ℂ := fun k =>
      ev (W 4 (simpleEq 4 1 (by norm_num)).symbol : ArithmeticFunction K)
        (algebraMap K ℂ α ^ (![1, 4, 8, 1] k))
    let u' : Fin m' → ℂ := fun i => II181.valAt (q := 4) N ℂ α F (level i) (z i)
    RingHom.ker (aeval (R := K) (Sum.elim u u')) =
      Ideal.map (rename (R := K) Sum.inl) (RingHom.ker (aeval (R := K) u)) ⊔
      Ideal.map (rename (R := K) Sum.inr) (RingHom.ker (aeval (R := K) u')) := by
  have h := ((mixed_weights_complex (C := C) t N j α (by norm_num) (by norm_num) test ha hz nodes F
    sol 2 (fun _ => simpleEq 4 1 (by norm_num))).1 4 (fun k => (![0, 0, 1, 1] k, ![1, 4, 8, 1] k))
    (by intro k; fin_cases k <;> norm_num) m' z level).1
  exact h

end PartOne

section Convergence
variable {l q : ℕ} {K : Type} [Field K] [CharZero K] {Ω : Type} [NormedField Ω] [CompleteSpace Ω]
  [Algebra K Ω]

omit [CharZero K] in
/-- The value `W_i(β)` is the sum of a convergent series at every place at which the coefficients
have polynomial growth; `Ω = ℂ` and the ultrametric fields over `ℚ_p` satisfy the hypotheses. -/
theorem constant_series_summable (hq : 2 ≤ q) (S : ConstEq l q) {β : Ω} (hβ : ‖β‖ < 1) :
    Summable (fun n => algebraMap K Ω ((W q S.symbol : ArithmeticFunction K) n) * β ^ n) :=
  (polyBounded_W hq S.symbol).summable hβ

end Convergence

end CandidateII.Joint
