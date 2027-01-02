import CandidateI.Principal
import CandidateI.Sections.ThreePrime
import CandidateI.Text.SolutionF235

/-!
# Article I, Section 1, "Three primes at the same point"

The weights `ν_2`, `ν_3`, `ν_2 ν_3`, `ν_5`, `ν_2 ν_3 ν_5` at `2/3`; `f_i(z) = ∑_{n ≥ 1} a_i(n) z^n` (`weight`, `series`).

* `first_four`: the first four satisfy the hypothesis of Theorem 2.8 with the two-prime face `2, 3` and the powers of `5`, and their values are independent.
* `rank_five_at_one_place`: Theorem 2.1 (c) gives rank five at the real or the `2`-adic place.
* `rank_five_real`: Corollary 1.1 gives rank five at the real place.
* `rank_five_two_adic`: Corollary 15.4 gives rank five at the `2`-adic place.

That the last weight is outside every support criterion is `CandidateI.Sections.three_prime_family`.
-/

set_option autoImplicit false

open ArticleI NumberField I4Base I4Base.Valuation I4Descenso I4Contacto MvPolynomial
open ArticleI.Manuscript (RegularOperator operateRow)
open CandidateI.Thin CandidateI.Thin.Final
open CandidateI.Trace.Entries CandidateI.Trace.Cover
open CandidateI.Text.SolutionF235 (two_thirds_small two_thirds_complex two_thirds_place)
open scoped Classical

namespace CandidateI.Text.FiveWeights
noncomputable section

/-! ### The product of the valuations of some primes -/

section Products
variable {S : Alphabet}

/-- The exponent vector with the entries `1` on `T` and `0` outside `T`. -/
def mark (T : Finset S) : S →₀ ℕ := Finsupp.equivFunOnFinite.symm fun p => if p ∈ T then 1 else 0

theorem mark_apply (T : Finset S) (p : S) : mark T p = if p ∈ T then 1 else 0 := rfl

theorem mark_injective : Function.Injective (mark : Finset S → S →₀ ℕ) := by
  intro T U h
  ext p
  have e := DFunLike.congr_fun h p
  rw [mark_apply, mark_apply] at e
  by_cases hT : p ∈ T <;> by_cases hU : p ∈ U <;> simp [hT, hU] at e ⊢

theorem mark_ne_zero {T : Finset S} (ne : T.Nonempty) : mark T ≠ 0 := by
  obtain ⟨p, hp⟩ := ne
  intro h
  have e := DFunLike.congr_fun h p
  rw [mark_apply, ite_eq_left hp] at e
  exact one_ne_zero e

/-- The series of the weight `∏_{p ∈ T} ν_p`, for `T` nonempty. -/
theorem valuationSeries_mark {T : Finset S} (ne : T.Nonempty) :
    valuationSeries (monomial (mark T) (1 : K)) =
      PowerSeries.mk fun n => ((∏ p ∈ T, n.factorization p : ℕ) : K) := by
  obtain ⟨q, hq⟩ := ne
  refine congrArg PowerSeries.mk (funext fun n => ?_)
  by_cases hn : n = 0
  · rw [ite_eq_left hn, hn, Finset.prod_eq_zero hq (by simp), Nat.cast_zero]
  · rw [ite_eq_right hn, eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp only [mark_apply, pow_ite, pow_one, pow_zero, Finset.prod_ite_mem, Finset.univ_inter, Nat.cast_prod]

/-- The symbol of the weight `∏_{p ∈ T} ν_p` at the seed `z/(1 - z)` is `∏_{p ∈ T} X_p/(1 - X_p)`. -/
def symbol (T : Finset S) : RowRing S := ∏ p ∈ T, (MvPowerSeries.X p * (1 - MvPowerSeries.X p)⁻¹)

theorem symbol_eq (T : Finset S) : symbol T = operatorMonomial (mark T) := by
  have factor (p : S) : binomialCoordinate p = MvPowerSeries.X p * (1 - MvPowerSeries.X p)⁻¹ := by
    have unit : MvPowerSeries.constantCoeff (1 - MvPowerSeries.X p : RowRing S) ≠ 0 := by simp
    calc binomialCoordinate p = (1 - MvPowerSeries.X p) * (1 - MvPowerSeries.X p)⁻¹ * binomialCoordinate p := by
          rw [MvPowerSeries.mul_inv_cancel _ unit, one_mul]
      _ = (1 - MvPowerSeries.X p) * binomialCoordinate p * (1 - MvPowerSeries.X p)⁻¹ := mul_right_comm _ _ _
      _ = _ := by rw [binomialCoordinate_clear p]
  simp only [symbol, operatorMonomial, mark_apply, pow_ite, pow_one, pow_zero, Finset.prod_ite_mem, Finset.univ_inter, factor]

theorem binomialProduct_mark (T : Finset S) : binomialProduct (mark T) = monomial (mark T) (1 : K) := by
  have one (p : S) : binomialAt p 1 = X p := by
    simp [binomialAt, choosePolynomial, descPochhammer_one]
  have zero (p : S) : binomialAt p 0 = 1 := by simp [binomialAt]
  rw [binomialProduct, monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [mark_apply]
  by_cases h : p ∈ T
  · rw [ite_eq_left h, one, pow_one]
  · rw [ite_eq_right h, zero, pow_zero]

theorem symbol_action (hS : PrimeSet S) {T : Finset S} (ne : T.Nonempty) :
    Operators.action hS (column (some Cons.labelOne) (fun _ : Unit => symbol T) ()) =
      PowerSeries.mk fun n => ((∏ p ∈ T, n.factorization p : ℕ) : K) := by
  have one : Operators.action hS (column (some Cons.labelOne) (fun _ : Unit => symbol T) ()) = operateRow hS (symbol T) (basisSeed (some Cons.labelOne)) :=
    (Finset.sum_coe_sort ({some Cons.labelOne} : Labels) fun j => operateRow hS (symbol T) (basisSeed j)).trans (Finset.sum_singleton _ _)
  rw [one, ← valuationSeries_mark ne, valuationSeries_action hS, ← binomialProduct_mark, valuationSymbol_binomial, ← symbol_eq]
  rfl

theorem symbol_regular (T : Finset S) : RegularOperator S (symbol T) := by
  rw [symbol_eq, ← valuationSymbol_binomial]
  exact valuationSymbol_regular _

/-- An exponent vector in the support of `∏_{p ∈ T} X_p/(1 - X_p)` vanishes outside `T`. -/
theorem symbol_support {T : Finset S} {a : S →₀ ℕ} (h : MvPowerSeries.coeff a (symbol T) ≠ 0) {p : S} (hp : p ∉ T) :
    a p = 0 := by
  rw [symbol, CandidateI.Trace.Examples.coeff_weight_aux] at h
  by_contra ne
  exact h (ite_eq_right fun c => ne (c.2 p hp))

end Products

/-! ### The five weights -/

/-- The weights `ν_2`, `ν_3`, `ν_2 ν_3`, `ν_5`, `ν_2 ν_3 ν_5`. Here `ν_p(n)` is `n.factorization p`. -/
def weight (i : Fin 5) (n : ℕ) : ℕ :=
  ![n.factorization 2, n.factorization 3, n.factorization 2 * n.factorization 3, n.factorization 5,
    n.factorization 2 * n.factorization 3 * n.factorization 5] i

/-- `f_i(z) = ∑_{n ≥ 1} a_i(n) z^n` for the weight `a_i`. -/
def series (i : Fin 5) : Series := PowerSeries.mk fun n => (weight i n : K)

/-- The primes in the weight `i`. -/
def primes : Fin 5 → Finset three := ![{p2}, {p3}, {p2, p3}, {p5}, {p2, p3, p5}]

theorem primes_nonempty (i : Fin 5) : (primes i).Nonempty := by
  fin_cases i <;> simp [primes]

theorem primes_injective : Function.Injective primes := by
  have h : ∀ i j : Fin 5, primes i = primes j → i = j := by
    unfold primes
    decide
  exact fun i j => h i j

theorem weight_eq (i : Fin 5) (n : ℕ) : weight i n = ∏ p ∈ primes i, n.factorization p := by
  fin_cases i <;> simp [weight, primes, Finset.prod_insert, mul_assoc]

theorem series_eq (i : Fin 5) : series i = valuationSeries (monomial (mark (primes i)) (1 : K)) := by
  rw [valuationSeries_mark (primes_nonempty i), series]
  simp only [weight_eq]

/-- The terms of the sum of `f_i` at `2/3`, in any field that contains `K`. -/
theorem term_eq {E : Type} [Field E] (φ : K →+* E) (i : Fin 5) (n : ℕ) :
    (weight i n : E) * (2 / 3) ^ n = φ (PowerSeries.coeff n (series i)) * φ (2 / 3) ^ n := by
  rw [series, PowerSeries.coeff_mk, map_natCast, map_div₀, map_ofNat, map_ofNat]

theorem solution (i : Fin 5) : SolutionOn three (series i) := by
  rw [series_eq]
  exact valuationSolution three_prime _

/-- The five classes modulo rational functions are linearly independent. -/
theorem classes : LinearIndependent K (cl ∘ series) := by
  have h := monomialClasses three_prime (fun i : Fin 5 => mark (primes i)) (fun _ _ e => primes_injective (mark_injective e))
    fun i => mark_ne_zero (primes_nonempty i)
  rwa [show cl ∘ series = cl ∘ valuationSeries ∘ fun i => monomial (mark (primes i)) (1 : K) from
    funext fun i => congrArg cl (series_eq i)]

/-! ### Theorem 2.8 for the first four weights -/

/-- The list of the symbols of `ν_2`, `ν_3`, `ν_2 ν_3`, `ν_5` at the seed `z/(1 - z)`. -/
def fourSymbols : Fin 4 → (({some Cons.labelOne} : Labels) : Type) → RowRing three :=
  column (some Cons.labelOne) fun i => symbol (primes i.castSucc)

/-- **Section 1, "Three primes at the same point"**: "The two-prime face and the additional ray of powers of five give independence for the first four by
Theorem 2.8." The symbols are those of the four weights; every supported dilation `s` satisfies (i) of Theorem 2.8 for the primes `2, 3`, with
constant `1`, or is a power of `5`; and the values at `2/3` are algebraically independent, by Theorem 2.8. Uses: none. -/
theorem first_four :
    (∀ i, Operators.action three_prime (fourSymbols i) = series i.castSucc) ∧
    (∀ s ∈ listSupport fourSymbols,
      (s : ℝ) / ((2 : ℝ) ^ s.factorization 2 * (3 : ℝ) ^ s.factorization 3) ≤ 1 ∨ ∃ j : ℕ, s = 5 ^ j) ∧
    AlgebraicIndependent K fun i : Fin 4 => ∑' n, (weight i.castSucc n : ℂ) * (2 / 3) ^ n := by
  have act (i : Fin 4) : Operators.action three_prime (fourSymbols i) = series i.castSucc := by
    refine (symbol_action three_prime (primes_nonempty i.castSucc)).trans ?_
    rw [series]
    simp only [weight_eq]
  have supp : ∀ s ∈ listSupport fourSymbols,
      (s : ℝ) / ((2 : ℝ) ^ s.factorization 2 * (3 : ℝ) ^ s.factorization 3) ≤ 1 ∨ ∃ j : ℕ, s = 5 ^ j := by
    rintro s ⟨i, j, a, h, rfl⟩
    have h' : MvPowerSeries.coeff a (symbol (primes i.castSucc)) ≠ 0 := h
    have out (p : three) (hp : p ∉ primes i.castSucc) : a p = 0 := symbol_support h' hp
    have val : index three a = 2 ^ a p2 * (3 ^ a p3 * 5 ^ a p5) := by
      rw [index, CandidateI.Sections.prod_three]
    have f2 : (index three a).factorization 2 = a p2 := indexFactor three_prime a p2
    have f3 : (index three a).factorization 3 = a p3 := indexFactor three_prime a p3
    have face (h5 : a p5 = 0) : (index three a : ℝ) /
        ((2 : ℝ) ^ (index three a).factorization 2 * (3 : ℝ) ^ (index three a).factorization 3) ≤ 1 := by
      rw [f2, f3, val, h5]
      push_cast
      rw [mul_one]
      exact (div_self (by positivity)).le
    fin_cases i
    · exact Or.inl (face (out p5 (by decide)))
    · exact Or.inl (face (out p5 (by decide)))
    · exact Or.inl (face (out p5 (by decide)))
    · refine Or.inr ⟨a p5, ?_⟩
      rw [val, out p2 (by decide), out p3 (by decide)]
      simp
  refine ⟨act, supp, ?_⟩
  have reg : ∀ i j, RegularOperator three (fourSymbols i j) := fun i _ => symbol_regular _
  obtain ⟨y, abs, -, ker⟩ := CandidateI.Principal.theorem_2_8 three_prime fourSymbols reg 2 3
    (by simp) (by simp) (by norm_num) 1 1 one_pos le_rfl (fun _ : Unit => 5) (fun _ => by norm_num)
    (fun s hs => (supp s hs).imp (fun h => by exact_mod_cast h) fun ⟨j, hj⟩ => Or.inr ⟨(), 1, j, le_rfl, by simp, by rw [one_mul]; exact hj⟩)
    (2 / 3) (by norm_num) two_thirds_complex
  have li : LinearIndependent K (cl ∘ fun i => Operators.action three_prime (fourSymbols i)) := by
    rw [show (cl ∘ fun i => Operators.action three_prime (fourSymbols i)) = (cl ∘ series) ∘ Fin.castSucc from
      funext fun i => congrArg cl (act i)]
    exact classes.comp _ (Fin.castSucc_injective 4)
  have bot := ker.trans ((congrArg Ideal.span (idealForms_eq three_prime fourSymbols reg (2 / 3))).trans
    (CandidateI.Powers.span_generators_eq_bot (2 / 3) li))
  have ai := algebraicIndependent_iff_ker_eq_bot.mpr bot
  have values : (fun i : Fin 4 => ∑' n, (weight i.castSucc n : ℂ) * (2 / 3) ^ n) = y := funext fun i => by
    have h := abs i
    rw [act i] at h
    exact (tsum_congr (term_eq embed i.castSucc)).trans h.1.tsum_eq
  rw [values]
  exact ai

/-! ### All five weights -/

/-- **Section 1, "Three primes at the same point"**: "Theorem 2.1 (c) gives rank five at the real or the `2`-adic place." For the given complex embedding and any
`2`-adic realization `φ`, the five values at `2/3` are algebraically independent in at least one of the two. Uses: input (a). -/
theorem rank_five_at_one_place [ExternalInput.Evertse] (w : FinitePlace ℚ) (h2 : w 2 < 1) (φ : K →+* FiniteEvaluationField w) :
    AlgebraicIndependent K (fun i => ∑' n, (weight i n : ℂ) * (2 / 3) ^ n) ∨
      (let _ := φ.toAlgebra
       AlgebraicIndependent K fun i => ∑' n, (weight i n : FiniteEvaluationField w) * (2 / 3) ^ n) := by
  have mem (i : Fin 5) : series i ∈ operatorSeries := ⟨three, solution i⟩
  refine (two_thirds_place w h2 φ).imp (fun h => ?_) fun h => ?_
  · have ai : AlgebraicIndependent K fun i => Specialization.value embed (series i) (embed (2 / 3)) :=
      h (Fin 5) series mem classes
    convert ai using 1
    funext i
    exact tsum_congr (term_eq embed i)
  · intro _
    have ai : AlgebraicIndependent K fun i => Specialization.value φ (series i) (φ (2 / 3)) :=
      h (Fin 5) series mem classes
    convert ai using 1
    funext i
    exact tsum_congr (term_eq φ i)

/-- **Section 1, "Three primes at the same point"**: "Corollary 1.1 gives rank five at the real place": the values at `2/3` are algebraically independent. Uses: none. -/
theorem rank_five_real : AlgebraicIndependent K fun i => ∑' n, (weight i n : ℂ) * (2 / 3) ^ n := by
  have ai := I6B.monomials_all (α := 2 / 3) three_prime ⟨by norm_num, two_thirds_complex⟩ (fun i : Fin 5 => mark (primes i))
    (fun _ _ e => primes_injective (mark_injective e)) fun i => mark_ne_zero (primes_nonempty i)
  convert ai using 1
  funext i
  rw [valuationValue_eq_germ, ← series_eq]
  exact tsum_congr (term_eq embed i)

/-- **Section 1, "Three primes at the same point"**: Corollary 15.4 gives rank five "at the `2`-adic place": in every `2`-adic realization `φ` the values at `2/3` are
algebraically independent. Uses: none. -/
theorem rank_five_two_adic (w : FinitePlace ℚ) (h2 : w 2 < 1) (φ : K →+* FiniteEvaluationField w) :
    let _ := φ.toAlgebra
    AlgebraicIndependent K fun i => ∑' n, (weight i n : FiniteEvaluationField w) * (2 / 3) ^ n := by
  intro _
  let P : Fin 5 → MvPolynomial three K := fun i => monomial (mark (primes i)) 1
  let a (i : Fin 5) : I6B.Weight three 1 1 (P i).totalDegree := I6B.plain (P i)
  have seq (i : Fin 5) : PowerSeries.mk (a i).seq = series i := (I6B.plain_series three_prime (P i)).trans (series_eq i).symm
  obtain ⟨y, abs, -, ker⟩ := CandidateI.Principal.corollary_15_4 (I6B.prime_bases three_prime) (fun _ => 1)
    (fun _ => 1) (fun i => (P i).totalDegree) a (2 / 3) (by norm_num) ℚ (.inr w) φ (two_thirds_small w h2 φ)
  have bot : RingHom.ker (aeval y : MvPolynomial (Fin 5) K →ₐ[K] FiniteEvaluationField w).toRingHom = ⊥ := by
    refine ker.trans ?_
    rw [Ideal.span_eq_bot]
    rintro _ ⟨c, k, per, sum, rfl⟩
    have zero : ∀ i, c i = 0 := by
      refine Fintype.linearIndependent_iff.mp classes c ?_
      have e : PowerSeries.mk (fun n => ∑ i, c i * (a i).seq n) = ∑ i, c i • series i := by
        simp only [← seq]
        ext n
        simp
      have r := I6B.periodic_rational per
      rw [e] at r
      have m : cl (∑ i, c i • series i) = 0 := (Submodule.Quotient.mk_eq_zero rational).mpr r
      rw [map_sum] at m
      simpa only [map_smul, Function.comp_apply] using m
    have k0 : k = 0 := by
      have vanish : (fun n => φ (∑ i, c i * (a i).seq n) * φ (2 / 3) ^ n) = fun _ => 0 := by
        funext n
        simp [zero]
      refine φ.injective ?_
      rw [map_zero]
      exact (vanish ▸ sum).unique hasSum_zero
    simp [zero, k0]
  have ai := algebraicIndependent_iff_ker_eq_bot.mpr bot
  have values : (fun i => ∑' n, (weight i n : FiniteEvaluationField w) * (2 / 3) ^ n) = y := funext fun i => by
    have h := abs i
    rw [seq i] at h
    exact (tsum_congr (term_eq φ i)).trans h.1.tsum_eq
  rw [values]
  exact ai

end
end CandidateI.Text.FiveWeights
