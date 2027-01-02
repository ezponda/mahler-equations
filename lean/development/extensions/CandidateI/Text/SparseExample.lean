import CandidateI.Principal
import CandidateI.Sections.SparseExamples
import CandidateI.Opening.Divisors

/-!
# Article I, Section 14: the paragraph after Theorem 14.1

`F_B(z) = ∑_a [X^a]B z^{s(a)}` is `operateRow hS B PowerSeries.X`, the symbol `B` applied to the seed `ι(z) = z`.
A rational symbol is a power series `B` with `RegularOperator S B`, and its class modulo polynomials is
`(Operators.polynomialRows S).mkQ B`.

* `value_transcendental`: one symbol with nonzero class has a transcendental value.
* `multinomial_symbol`: `1/(1 - ∑_i X_i)`, for every nonempty set of primes.
* `joint_list`: "It also applies to the joint list of any number of rational symbols on `ι`."
* `fredholm_combinations`: "Finite linear combinations give the corresponding combinations of dilates."
* `symbol_one_sub_two_mul`: "including `1/(1 - 2X_1)` in one variable".
* `polynomial_operators_absorbed`: "Polynomial operators on rational seeds regular at the required points can be absorbed
  into the `β_i`."
* `operator_on_geometric_seed`: "A general operator on `z/(1 - z)` produces multiples of each `s(a)`, outside the support
  used below."

The assertions on values use input (b), as Theorem 14.1. The other sentences of the paragraph are the nonzero class, the
equation of `G_S` and the value at `2/3` (`CandidateI.Sections.pascal_class`, `pascal_equation`,
`three_prime_series_transcendental`), the dilates of Fredholm series (`CandidateI.Sections.fredholm_dilate`), the lower bound
(`polynomial_seed_lower_bound`) and a reference to the literature, which has no formal counterpart.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto MvPolynomial
open scoped Classical

namespace CandidateI.Text.SparseExample
noncomputable section

variable {S : Alphabet}

/-! ### The theorem for a list on the seed `ι` -/

/-- The value at `α` of the series `F_B` is `∑_a [X^a]B α^{s(a)}`. -/
theorem value_eq (hS : PrimeSet S) {B : RowRing S} (reg : RegularOperator S B) {α : K} (lt : ‖embed α‖ < 1) :
    Absolute embed (embed α) (operateRow hS B PowerSeries.X)
      (∑' a : S →₀ ℕ, embed (MvPowerSeries.coeff a B) * embed α ^ index S a) := by
  have inj := indexInj hS
  have out : ∀ n ∉ Set.range (index S), placeTerm embed (embed α) (operateRow hS B PowerSeries.X) n = 0 := by
    intro n hn
    rw [placeTerm, CandidateI.PascalMultinomial.coeff_operateRow_X_zero hS B hn, map_zero, zero_mul]
  have eq : placeTerm embed (embed α) (operateRow hS B PowerSeries.X) ∘ index S =
      fun a => embed (MvPowerSeries.coeff a B) * embed α ^ index S a := by
    funext a
    rw [Function.comp_apply, placeTerm, CandidateI.PascalMultinomial.coeff_operateRow_X]
  have s := CandidateI.PrincipalFamily.symbolSum hS embed reg lt
  constructor
  · rw [← inj.hasSum_iff out, eq]
    exact s.of_norm.hasSum
  · refine (inj.summable_iff fun n hn => ?_).mp (s.congr fun a => ?_)
    · rw [out n hn, norm_zero]
    · exact (congrArg norm (congrFun eq a)).symm

/-- **After Theorem 14.1**: "It also applies to the joint list of any number of rational symbols on `ι`." For any family of
rational symbols `B_i` on a finite set `S` of primes, finite or not, and every algebraic `α` with `0 < |α| < 1` in the given complex
embedding: `y_i = ∑_a [X^a]B_i α^{s(a)}` is the value `F_{B_i}(α)`; the values of a finite sublist have transcendence degree
over `K` equal to the dimension of the span of its classes modulo polynomials; and if the classes are linearly independent,
the values are algebraically independent over `K`.
Uses: input (b). -/
theorem joint_list [ExternalInput.Logarithms] (hS : PrimeSet S) {I : Type} (B : I → RowRing S)
    (reg : ∀ i, RegularOperator S (B i)) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let y : I → ℂ := fun i => ∑' a : S →₀ ℕ, embed (MvPowerSeries.coeff a (B i)) * embed α ^ index S a
    (∀ i, Absolute embed (embed α) (operateRow hS (B i) PowerSeries.X) (y i)) ∧
    (∀ J : Finset I, Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun j : J => y j)) =
      (Module.finrank K (Submodule.span K
        (Set.range fun j : J => (Operators.polynomialRows S).mkQ (B j))) : Cardinal)) ∧
    (LinearIndependent K (fun i => (Operators.polynomialRows S).mkQ (B i)) → AlgebraicIndependent K y) := by
  intro y
  have sublist (J : Type) [Fintype J] (g : J → I) :
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun j => y (g j))) =
        (Module.finrank K (Submodule.span K
          (Set.range fun j => (Operators.polynomialRows S).mkQ (B (g j)))) : Cardinal) ∧
      (LinearIndependent K (fun j => (Operators.polynomialRows S).mkQ (B (g j))) →
        AlgebraicIndependent K fun j => y (g j)) := by
    have h := CandidateI.Principal.theorem_14_1 hS (fun j => B (g j)) (fun j => reg (g j)) (fun _ => 0) α
      nz lt
    have move (ξ : J → ℂ) (e : ξ = fun j => y (g j)) {d : Cardinal}
        (rank : Algebra.trdeg K (IntermediateField.adjoin K (Set.range ξ)) = d) :
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun j => y (g j))) = d := by
      rw [← e]
      exact rank
    refine ⟨move _ (funext fun j => (show embed 0 + y (g j) = y (g j) by rw [map_zero, zero_add])) h.2.1, fun ind => ?_⟩
    simp only [map_zero, zero_add, sub_zero] at h
    rw [algebraicIndependent_iff_ker_eq_bot]
    refine h.2.2.trans ?_
    rw [Ideal.span_eq_bot]
    rintro _ ⟨c, k, mem, hk, rfl⟩
    have zero : ∀ j, c j = 0 := by
      refine Fintype.linearIndependent_iff.mp ind c ?_
      have m := (Submodule.Quotient.mk_eq_zero _).mpr mem
      rw [← Submodule.mkQ_apply] at m
      simpa only [map_sum, map_smul] using m
    have k0 : k = 0 := by
      refine embed.injective ?_
      rw [hk, map_zero]
      simp [zero]
    simp [zero, k0]
  refine ⟨fun i => value_eq hS (reg i) lt, fun J => (sublist J fun j => j).1, fun ind => ?_⟩
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  have : Fintype t := ht.fintype
  exact (sublist t fun j => j).2 (ind.comp _ Subtype.val_injective)

/-- **Theorem 14.1 for one symbol**: a rational symbol with nonzero class modulo polynomials has a transcendental value at every
algebraic `α` with `0 < |α| < 1`. Uses: input (b). -/
theorem value_transcendental [ExternalInput.Logarithms] (hS : PrimeSet S) {B : RowRing S} (reg : RegularOperator S B)
    (class_ne : (Operators.polynomialRows S).mkQ B ≠ 0) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    Transcendental K (∑' a : S →₀ ℕ, embed (MvPowerSeries.coeff a B) * embed α ^ index S a) :=
  algebraicIndependent_unique_type_iff.mp
    ((joint_list hS (fun _ : Unit => B) (fun _ => reg) α nz lt).2.2 (linearIndependent_unique_iff.mpr class_ne))

/-! ### The symbols named in the text -/

/-- **After Theorem 14.1**: the theorem applies to "`1/(1 - ∑_i X_i)` in several variables". The symbol is regular, its class is not zero, its
coefficients are the multinomial numbers, and the value `G_S(α)` of its series is transcendental, for every nonempty finite set
`S` of primes and every algebraic `α` with `0 < |α| < 1`. Uses: input (b). -/
theorem multinomial_symbol [ExternalInput.Logarithms] (hS : PrimeSet S) (ne : S.Nonempty) (α : K) (nz : α ≠ 0)
    (lt : ‖embed α‖ < 1) :
    let B : RowRing S := (1 - ∑ p : S, MvPowerSeries.X p)⁻¹
    RegularOperator S B ∧ (Operators.polynomialRows S).mkQ B ≠ 0 ∧
      (∀ a : S →₀ ℕ, MvPowerSeries.coeff a B = (Nat.multinomial Finset.univ a : K)) ∧
      Transcendental K (∑' a : S →₀ ℕ, (Nat.multinomial Finset.univ a : ℂ) * embed α ^ index S a) := by
  intro B
  have cast : ((1 - ∑ p : S, (X p : MvPolynomial S K) : MvPolynomial S K) : RowRing S) = 1 - ∑ p : S, MvPowerSeries.X p := by
    change MvPolynomial.coeToMvPowerSeries.ringHom (1 - ∑ p : S, (X p : MvPolynomial S K)) = _
    rw [map_sub, map_one, map_sum]
    exact congrArg (1 - ·) (Finset.sum_congr rfl fun p _ => MvPolynomial.coe_X p)
  have unit : MvPowerSeries.constantCoeff (1 - ∑ p : S, MvPowerSeries.X p : RowRing S) ≠ 0 := by
    simp
  have inv : ((1 - ∑ p : S, (X p : MvPolynomial S K) : MvPolynomial S K) : RowRing S) * B = 1 := by
    rw [cast]
    exact MvPowerSeries.mul_inv_cancel _ unit
  obtain ⟨reg, class_ne⟩ := CandidateI.Sections.pascal_class ne inv
  have coe (a : S →₀ ℕ) : MvPowerSeries.coeff a B = (Nat.multinomial Finset.univ a : K) := by
    rw [CandidateI.Sections.pascal_unique inv, CandidateI.PascalMultinomial.coeff_multinomialSeries]
  refine ⟨reg, class_ne, coe, ?_⟩
  have h := value_transcendental hS reg class_ne α nz lt
  simpa only [coe, map_natCast] using h

/-- **After Theorem 14.1**: the theorem applies to "`1/(1 - 2X_1)` in one variable". For a prime `p ∈ S` the symbol `1/(1 - 2X_p)` is regular, its
class is not zero, its series is `∑_n 2^n z^{p^n}`, and the value of this series at every algebraic `α` with `0 < |α| < 1` is
transcendental. Uses: input (b). -/
theorem symbol_one_sub_two_mul [ExternalInput.Logarithms] (hS : PrimeSet S) (p : S) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let B : RowRing S := (1 - 2 * MvPowerSeries.X p)⁻¹
    RegularOperator S B ∧ (Operators.polynomialRows S).mkQ B ≠ 0 ∧
      (∀ a : S →₀ ℕ, MvPowerSeries.coeff a B = if a = Finsupp.single p (a p) then 2 ^ a p else 0) ∧
      Absolute embed (embed α) (operateRow hS B PowerSeries.X) (∑' n : ℕ, 2 ^ n * embed α ^ (p : ℕ) ^ n) ∧
      Transcendental K (∑' n : ℕ, 2 ^ n * embed α ^ (p : ℕ) ^ n) := by
  intro B
  have unit : MvPowerSeries.constantCoeff (1 - 2 * MvPowerSeries.X p : RowRing S) ≠ 0 := by
    simp
  have cast : ((1 - 2 * X p : MvPolynomial S K) : RowRing S) = 1 - 2 * MvPowerSeries.X p := by
    change MvPolynomial.coeToMvPowerSeries.ringHom (1 - 2 * X p : MvPolynomial S K) = _
    rw [map_sub, map_one, map_mul, map_ofNat, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  have inv : (1 - 2 * MvPowerSeries.X p : RowRing S) * B = 1 := MvPowerSeries.mul_inv_cancel _ unit
  -- the coefficients
  let B' : RowRing S := fun a => if a = Finsupp.single p (a p) then 2 ^ a p else 0
  have cB (a : S →₀ ℕ) : MvPowerSeries.coeff a B' = if a = Finsupp.single p (a p) then 2 ^ a p else 0 := rfl
  have mono : (2 * MvPowerSeries.X p : RowRing S) = MvPowerSeries.monomial (Finsupp.single p 1) 2 := by
    have two : (2 : RowRing S) = MvPowerSeries.C 2 := (map_ofNat MvPowerSeries.C 2).symm
    rw [two, ← MvPowerSeries.smul_eq_C_mul, MvPowerSeries.X_def, ← map_smul, smul_eq_mul, mul_one]
  have inv' : (1 - 2 * MvPowerSeries.X p : RowRing S) * B' = 1 := by
    ext a
    rw [mono, sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul, cB, cB, MvPowerSeries.coeff_one]
    by_cases le : Finsupp.single p 1 ≤ a
    · have pos : 1 ≤ a p := by simpa using le p
      have a0 : a ≠ 0 := by
        rintro rfl
        simp at pos
      have at_p : (a - Finsupp.single p 1 : S →₀ ℕ) p = a p - 1 := by simp
      have iff : (a - Finsupp.single p 1 = Finsupp.single p ((a - Finsupp.single p 1 : S →₀ ℕ) p)) ↔
          a = Finsupp.single p (a p) := by
        rw [at_p]
        constructor
        · intro h
          have e := congrArg (· + Finsupp.single p 1) h
          simp only [tsub_add_cancel_of_le le, ← Finsupp.single_add, Nat.sub_add_cancel pos] at e
          exact e
        · intro h
          nth_rewrite 1 [h]
          rw [← Finsupp.single_tsub]
      rw [ite_eq_left le, ite_eq_right a0]
      by_cases h : a = Finsupp.single p (a p)
      · rw [ite_eq_left h, ite_eq_left (iff.mpr h), at_p, ← pow_succ', Nat.sub_add_cancel pos, sub_self]
      · rw [ite_eq_right h, ite_eq_right (fun u => h (iff.mp u)), mul_zero, sub_self]
    · have zero : a p = 0 := by
        by_contra h
        exact le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))
      rw [ite_eq_right le, sub_zero, zero, Finsupp.single_zero, pow_zero]
  have coe : B = B' := by
    calc B = ((1 - 2 * MvPowerSeries.X p : RowRing S) * B') * B := by rw [inv', one_mul]
      _ = B' * ((1 - 2 * MvPowerSeries.X p : RowRing S) * B) := by ring
      _ = B' := by rw [inv, mul_one]
  have reg : RegularOperator S B :=
    ⟨1, 1 - 2 * X p, by simp, by rw [cast, inv, MvPolynomial.coe_one]⟩
  have class_ne : (Operators.polynomialRows S).mkQ B ≠ 0 := by
    intro zero
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Operators.mem_polynomialRows] at zero
    obtain ⟨P, hP⟩ := zero
    rw [← cast, ← hP, ← MvPolynomial.coe_mul, ← MvPolynomial.coe_one] at inv
    -- `1 - 2X_p` vanishes at `X_p = 1/2`
    have ev := congrArg (MvPolynomial.eval fun _ : S => (1 / 2 : K)) (MvPolynomial.coe_injective S K inv)
    simp at ev
  -- the series
  have sum : (∑' a : S →₀ ℕ, embed (MvPowerSeries.coeff a B) * embed α ^ index S a) =
      ∑' n : ℕ, 2 ^ n * embed α ^ (p : ℕ) ^ n := by
    have inj : Function.Injective fun n : ℕ => (Finsupp.single p n : S →₀ ℕ) := Finsupp.single_injective p
    rw [← inj.tsum_eq]
    · refine tsum_congr fun n => ?_
      have ind : index S (Finsupp.single p n) = (p : ℕ) ^ n := by
        unfold index
        rw [Finset.prod_eq_single p (fun q _ hq => by rw [Finsupp.single_eq_of_ne hq, pow_zero])
          (fun h => absurd (Finset.mem_univ p) h), Finsupp.single_eq_same]
      rw [coe, cB, Finsupp.single_eq_same, ite_eq_left rfl, ind, map_pow, map_ofNat]
    · intro a ha
      by_contra out
      refine ha ?_
      change embed (MvPowerSeries.coeff a B) * _ = 0
      rw [coe, cB, ite_eq_right fun h => out ⟨a p, h.symm⟩, map_zero, zero_mul]
  refine ⟨reg, class_ne, fun a => by rw [coe, cB], ?_, ?_⟩
  · rw [← sum]
    exact value_eq hS reg lt
  · rw [← sum]
    exact value_transcendental hS reg class_ne α nz lt

/-- The Fredholm series `f_b(z) = ∑_{n ≥ 0} z^{b^n}`. -/
def fredholm (b : ℕ) : Series := PowerSeries.mk fun n => if ∃ k : ℕ, n = b ^ k then 1 else 0

/-- **After Theorem 14.1**: each symbol `X^c/(1 - X^a)` with `a ≠ 0` is rational and regular at the origin, and "Finite linear combinations give the
corresponding combinations of dilates": the series of `∑_j λ_j X^{c_j}/(1 - X^{a_j})` on `ι` is `∑_j λ_j V_{s(c_j)} f_{s(a_j)}`.
So `joint_list` applies to such combinations. Uses: none. -/
theorem fredholm_combinations (hS : PrimeSet S) {J : Type} [Fintype J] (a c : J → S →₀ ℕ) (ha : ∀ j, a j ≠ 0) (lam : J → K) :
    let B : J → RowRing S := fun j =>
      MvPowerSeries.monomial (c j) 1 * (1 - MvPowerSeries.monomial (a j) 1)⁻¹
    (∀ j, RegularOperator S (B j)) ∧ (∀ j, 1 < index S (a j)) ∧
      operateRow hS (∑ j, lam j • B j) PowerSeries.X =
        ∑ j, lam j • V (index S (c j)) (fredholm (index S (a j))) := by
  intro B
  have unit (j : J) : MvPowerSeries.constantCoeff (1 - MvPowerSeries.monomial (a j) 1 : RowRing S) = 1 := by
    rw [map_sub, map_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
      ite_eq_right (Ne.symm (ha j)), sub_zero]
  have eq (j : J) : (1 - MvPowerSeries.monomial (a j) (1 : K)) * B j = MvPowerSeries.monomial (c j) 1 := by
    rw [mul_left_comm, MvPowerSeries.mul_inv_cancel _ (by rw [unit j]; exact one_ne_zero), mul_one]
  have cast (j : J) : ((1 - monomial (a j) 1 : MvPolynomial S K) : RowRing S) = 1 - MvPowerSeries.monomial (a j) 1 := by
    change MvPolynomial.coeToMvPowerSeries.ringHom (1 - monomial (a j) 1 : MvPolynomial S K) = _
    rw [map_sub, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
  refine ⟨fun j => ⟨monomial (c j) 1, 1 - monomial (a j) 1, ?_, ?_⟩,
    fun j => (CandidateI.Sections.fredholm_dilate hS (ha j) (eq j)).1, ?_⟩
  · rw [map_sub, map_one, MvPolynomial.constantCoeff_monomial, ite_eq_right (ha j), sub_zero]
  · rw [cast, eq, MvPolynomial.coe_monomial]
  · change operatorSeries hS PowerSeries.X (∑ j, lam j • B j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    congr 1
    refine (CandidateI.Sections.fredholm_dilate hS (ha j) (eq j)).2.trans ?_
    ext1 n
    rw [PowerSeries.coeff_subst_X_pow (indexPos hS (c j)).ne', Algebra.algebraMap_self_apply]
    simp only [V, fredholm, PowerSeries.coeff_mk]

/-! ### Polynomial operators on rational seeds -/

theorem regularValue_zero (α : K) : RegularValue 0 α 0 :=
  ⟨0, 1, ⟨by simp, by simp⟩, by simp, by simp⟩

theorem regularValue_add {f g : Series} {α x y : K} (hf : RegularValue f α x) (hg : RegularValue g α y) :
    RegularValue (f + g) α (x + y) := by
  obtain ⟨N, D, ⟨D0, hN⟩, hD, e⟩ := hf
  obtain ⟨N', D', ⟨D0', hN'⟩, hD', e'⟩ := hg
  refine ⟨D' * N + D * N', D * D', ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Polynomial.eval_mul]
    exact mul_ne_zero D0 D0'
  · rw [Polynomial.coe_mul, mul_add, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, ← hN, ← hN']
    ring
  · rw [Polynomial.eval_mul]
    exact mul_ne_zero hD hD'
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, e, e']
    ring

theorem regularValue_smul (c : K) {f : Series} {α x : K} (hf : RegularValue f α x) :
    RegularValue (c • f) α (c * x) := by
  obtain ⟨N, D, ⟨D0, hN⟩, hD, e⟩ := hf
  refine ⟨Polynomial.C c * N, D, ⟨D0, ?_⟩, hD, ?_⟩
  · rw [PowerSeries.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C, ← hN]
    ring
  · rw [Polynomial.eval_mul, Polynomial.eval_C, e, mul_assoc]

theorem regularValue_sum {J : Type} (s : Finset J) {f : J → Series} {α : K} {x : J → K}
    (h : ∀ j ∈ s, RegularValue (f j) α (x j)) : RegularValue (∑ j ∈ s, f j) α (∑ j ∈ s, x j) := by
  induction s using Finset.induction_on with
  | empty => simpa using regularValue_zero α
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact regularValue_add (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem regularValue_V {d : ℕ} (hd : 0 < d) {f : Series} {α x : K} (hf : RegularValue f (α ^ d) x) :
    RegularValue (V d f) α x := by
  obtain ⟨N, D, h, hD, e⟩ := hf
  refine ⟨_, _, repTranslate hd h, ?_, ?_⟩
  · rw [Polynomial.expand_eval]
    exact hD
  · rw [Polynomial.expand_eval, Polynomial.expand_eval, e]

/-- If `g` is a rational function without pole at `0` and at the points `α^{s(a)}`, `a` in the support of `P`, then `P(V) g` is a rational function
without pole at `0` and at `α`, with the value `∑_a [X^a]P g(α^{s(a)})`. -/
theorem regularValue_applyOp (hS : PrimeSet S) (P : MvPolynomial S K) {g : Series} {α : K} {x : (S →₀ ℕ) → K}
    (h : ∀ a ∈ P.support, RegularValue g (α ^ index S a) (x a)) :
    RegularValue (applyOp S P g) α (∑ a ∈ P.support, P.coeff a * x a) :=
  regularValue_sum _ fun a ha => regularValue_smul _ (regularValue_V (indexPos hS a) (h a ha))

/-- **After Theorem 14.1**: "Polynomial operators on rational seeds regular at the required points can be absorbed into the `β_i`." To each `F_{B_i}` add
`∑_j P_{ij}(V) g_j`, with polynomials `P_{ij}` and rational functions `g_j` regular at `0`. The required points are the `α^{s(a)}` with `a` in the support of
`P_{ij}`, and `x j a` is the value of `g_j` at `α^{s(a)}`. Then `∑_j P_{ij}(V) g_j` is a rational function regular at `α`, its value `β_i` lies in `K`, and
Theorem 14.1 holds for `ξ_i = β_i + F_{B_i}(α)`: the added terms change neither the rank nor the linear parts of the relations.
Uses: input (b). -/
theorem polynomial_operators_absorbed [ExternalInput.Logarithms] (hS : PrimeSet S) {I J : Type} [Fintype I] [Fintype J]
    (B : I → RowRing S) (reg : ∀ i, RegularOperator S (B i)) (P : I → J → MvPolynomial S K) (g : J → Series)
    (x : J → (S →₀ ℕ) → K) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1)
    (regular : ∀ i j, ∀ a ∈ (P i j).support, RegularValue (g j) (α ^ index S a) (x j a)) :
    let β : I → K := fun i => ∑ j, ∑ a ∈ (P i j).support, (P i j).coeff a * x j a
    let ξ : I → ℂ := fun i => embed (β i) + ∑' a : S →₀ ℕ, embed (MvPowerSeries.coeff a (B i)) * embed α ^ index S a
    (∀ i, RegularValue (∑ j, applyOp S (P i j) (g j)) α (β i)) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range ξ)) =
      (Module.finrank K (Submodule.span K
        (Set.range fun i => (Operators.polynomialRows S).mkQ (B i))) : Cardinal) ∧
    RingHom.ker (aeval ξ : MvPolynomial I K →ₐ[K] ℂ).toRingHom =
      Ideal.span {Q | ∃ (c : I → K) (k : K), (∑ i, c i • B i) ∈ Operators.polynomialRows S ∧
        embed k = ∑' a : S →₀ ℕ, embed (MvPowerSeries.coeff a (∑ i, c i • B i)) * embed α ^ index S a ∧
        Q = (∑ i, C (c i) * (X i - C (β i))) - C k} := by
  intro β ξ
  exact ⟨fun i => regularValue_sum _ fun j _ => regularValue_applyOp hS (P i j) (regular i j),
    (CandidateI.Principal.theorem_14_1 hS B reg β α nz lt).2⟩

/-! ### The seed `z/(1 - z)` -/

/-- **After Theorem 14.1**: "A general operator on `z/(1 - z)` produces multiples of each `s(a)`, outside the support used below." The coefficient of `z^n`, `n ≥ 1`, in
the series of `B` on `z/(1 - z)` is the sum of `[X^a]B` over the `a` with `s(a) ∣ n`. If `B ≠ 0`, some exponent with a nonzero coefficient is not in
`M_S = s(ℕ^S)`, the set that contains the exponents of every `F_B` on `ι`. Uses: none. -/
theorem operator_on_geometric_seed (hS : PrimeSet S) (B : RowRing S) :
    let F : Series := operateRow hS B CandidateI.Opening.unitSeries
    (∀ n : ℕ, n ≠ 0 → PowerSeries.coeff n F = ∑ᶠ (a : S →₀ ℕ) (_ : index S a ∣ n), MvPowerSeries.coeff a B) ∧
    (B ≠ 0 → ∃ n : ℕ, n ∉ Set.range (index S) ∧ PowerSeries.coeff n F ≠ 0) := by
  intro F
  have unit0 : PowerSeries.constantCoeff CandidateI.Opening.unitSeries = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, CandidateI.Opening.unitSeries, PowerSeries.coeff_mk, ite_eq_left rfl]
  have formula (n : ℕ) (hn : n ≠ 0) :
      PowerSeries.coeff n F = ∑ᶠ (a : S →₀ ℕ) (_ : index S a ∣ n), MvPowerSeries.coeff a B := by
    have term (a : S →₀ ℕ) : MvPowerSeries.coeff a B * PowerSeries.coeff n (V (index S a) CandidateI.Opening.unitSeries) =
        ∑ᶠ (_ : index S a ∣ n), MvPowerSeries.coeff a B := by
      rw [finsum_eq_if, V, PowerSeries.coeff_mk]
      by_cases d : index S a ∣ n
      · have q : n / index S a ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d) (indexPos hS a)).ne'
        rw [ite_eq_left d, ite_eq_left d, CandidateI.Opening.unitSeries, PowerSeries.coeff_mk, ite_eq_right q, mul_one]
      · rw [ite_eq_right d, ite_eq_right d, mul_zero]
    rw [operateRow_read hS B unit0 n, finsum_eq_sum_of_support_subset (s := operatorTerms hS n)]
    · exact Finset.sum_congr rfl fun a _ => term a
    · intro a ha
      by_contra out
      have big : n < index S a := by simpa [operatorTerms] using out
      refine ha ?_
      change (∑ᶠ (_ : index S a ∣ n), MvPowerSeries.coeff a B) = 0
      rw [finsum_eq_if, ite_eq_right fun d => (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d).not_gt big]
  refine ⟨formula, fun nz => ?_⟩
  -- an exponent vector with least dilation in the support, and a prime outside `S`
  obtain ⟨e, he, least⟩ := (measure (index S)).wf.has_min {a | MvPowerSeries.coeff a B ≠ 0} (by
    by_contra h
    exact nz (MvPowerSeries.ext fun a => by
      by_contra ha
      exact h ⟨a, ha⟩))
  obtain ⟨q, hq, out⟩ := Nat.infinite_setOfPred_prime.exists_notMem_finset S
  have qp : q.Prime := hq
  have coprime (a : S →₀ ℕ) : ¬ q ∣ index S a := by
    intro d
    obtain ⟨p, -, hp⟩ := (qp.prime.dvd_finsetProd_iff _).mp d
    exact out ((Nat.prime_dvd_prime_iff_eq qp (hS p.val p.property)).mp (qp.dvd_of_dvd_pow hp) ▸ p.property)
  have pos : q * index S e ≠ 0 := Nat.mul_ne_zero qp.ne_zero (indexPos hS e).ne'
  refine ⟨q * index S e, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    exact coprime a (ha ▸ dvd_mul_right _ _)
  · rw [formula _ pos, finsum_eq_single _ e]
    · rw [finsum_eq_if, ite_eq_left (dvd_mul_left _ _)]
      exact he
    · intro a ne
      rw [finsum_eq_if]
      by_cases d : index S a ∣ q * index S e
      · rw [ite_eq_left d]
        by_contra ha
        have co : (index S a).Coprime q := ((Nat.Prime.coprime_iff_not_dvd qp).mpr (coprime a)).symm
        have le := Nat.le_of_dvd (indexPos hS e) (co.dvd_of_dvd_mul_left d)
        have ge : ¬ index S a < index S e := least a ha
        exact ne (indexInj hS (le_antisymm le (not_lt.mp ge)))
      · rw [ite_eq_right d]

end
end CandidateI.Text.SparseExample
