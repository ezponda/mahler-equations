import CandidateI.Algebraic

/-!
# Article I: short clauses of the text that no earlier theorem states by itself

* `product_exponent`, `product_differences`: the proof of Proposition 8.5 (`diffspan`), the exponents of `P = P_1 ⋯ P_t`.
* `algebraic_over_two`: the proof of Proposition 8.6 (`twoforms`), (i) ⇒ (iii): `Δ` is algebraic over `K[X^{a₁}, X^{a₂}]`.
* `one_not_divisible`: Section 1.6, the numerator `1` is not divisible by `(1 - X_2)(1 - X_3)`.
* `one_prime_gap`: Section 14, for one prime the logarithmic gap is bounded below by a constant.
-/

set_option autoImplicit false
open MvPolynomial Module

namespace CandidateI.Sections

section Exponents
variable {σ K : Type*} [Field K]

/-- "Every exponent of `P` is a sum `a_1 + ⋯ + a_t` with `a_i ∈ supp P_i`." -/
theorem product_exponent {I : Type*} (s : Finset I) (P : I → MvPolynomial σ K) :
    ∀ x ∈ (∏ i ∈ s, P i).support, ∃ a : I → σ →₀ ℕ, (∀ i ∈ s, a i ∈ (P i).support) ∧ x = ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    refine ⟨fun _ => 0, by simp, ?_⟩
    rw [Finset.prod_empty, MvPolynomial.mem_support_iff, coeff_one] at hx
    rw [Finset.sum_empty]
    by_contra h
    exact hx (ite_eq_right (Ne.symm h))
  | insert j s hj ih =>
    intro x hx
    rw [Finset.prod_insert hj] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
    obtain ⟨a, ha, rfl⟩ := ih v hv
    refine ⟨Function.update a j u, fun i hi => ?_, ?_⟩
    · by_cases e : i = j
      · subst e; simpa using hu
      · rw [Function.update_of_ne e]
        exact ha i ((Finset.mem_insert.mp hi).resolve_left e)
    · rw [Finset.sum_insert hj, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have ne : i ≠ j := by rintro rfl; exact hj hi
      rw [Function.update_of_ne ne]

theorem vec_sum {I : Type*} (s : Finset I) (a : I → σ →₀ ℕ) :
    Width.vec (∑ i ∈ s, a i) = ∑ i ∈ s, Width.vec (a i) := by
  ext j
  simp [Width.vec, Finsupp.finsetSum_apply, Finset.sum_apply]

/-- **Proposition 8.5**, proof: "every difference of two exponents of `P = P_1 ⋯ P_t` lies in `L(P_1) + ⋯ + L(P_t)`". No condition on
the constant terms. -/
theorem product_differences {I : Type*} [Fintype I] (P : I → MvPolynomial σ K) {x y : σ →₀ ℕ}
    (hx : x ∈ (∏ i, P i).support) (hy : y ∈ (∏ i, P i).support) :
    Width.vec x - Width.vec y ∈ Width.diffSpace P := by
  obtain ⟨a, ha, rfl⟩ := product_exponent Finset.univ P x hx
  obtain ⟨b, hb, rfl⟩ := product_exponent Finset.univ P y hy
  rw [vec_sum, vec_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i hi => ?_
  exact Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨a i, ha i hi, b i, hb i hi, rfl⟩)

end Exponents

/-- **Proposition 8.6**, (i) ⇒ (iii): if the exponents of a nonconstant `Δ` span a space of dimension at most two, there are nonzero
`a₁, a₂` in its support such that every `X^a`, `a ∈ supp Δ`, and `Δ` itself are algebraic over `K[X^{a₁}, X^{a₂}]`, hence over the field
`K(X^{a₁}, X^{a₂})`. -/
theorem algebraic_over_two {σ K : Type*} [Field K] {Δ : MvPolynomial σ K} (nonconstant : ∃ a ∈ Δ.support, a ≠ 0)
    (hd : finrank ℚ (Submodule.span ℚ (Width.vec '' (Δ.support : Set (σ →₀ ℕ)))) ≤ 2) :
    ∃ a₁ ∈ Δ.support, ∃ a₂ ∈ Δ.support, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
      (∀ a ∈ Δ.support, IsAlgebraic (Algebraic.sub (k := K) a₁ a₂) (monomial a (1 : K))) ∧
      IsAlgebraic (Algebraic.sub (k := K) a₁ a₂) Δ := by
  classical
  obtain ⟨a₀, ha₀, ne₀⟩ := nonconstant
  let s : Set (σ → ℚ) := Width.vec '' {a | a ∈ Δ.support ∧ a ≠ 0}
  have hsf : s.Finite := (Δ.support.finite_toSet.subset fun a ha => ha.1).image _
  have hsle : Submodule.span ℚ s ≤ Submodule.span ℚ (Width.vec '' (Δ.support : Set (σ →₀ ℕ))) :=
    Submodule.span_mono (Set.image_mono fun a ha => ha.1)
  have : FiniteDimensional ℚ (Submodule.span ℚ (Width.vec '' (Δ.support : Set (σ →₀ ℕ)))) :=
    FiniteDimensional.span_of_finite ℚ (Δ.support.finite_toSet.image _)
  obtain ⟨u, ⟨a₁, ha₁, rfl⟩, v, ⟨a₂, ha₂, rfl⟩, huv⟩ :=
    Algebraic.exists_pair hsf ⟨_, a₀, ⟨ha₀, ne₀⟩, rfl⟩ ((Submodule.finrank_mono hsle).trans hd)
  have alg : ∀ a ∈ Δ.support, IsAlgebraic (Algebraic.sub (k := K) a₁ a₂) (monomial a (1 : K)) := by
    intro a ha
    have hmem : Width.vec a ∈ Submodule.span ℚ {Width.vec a₁, Width.vec a₂} := by
      by_cases a0 : a = 0
      · subst a0; rw [Width.vec_zero]; exact Submodule.zero_mem _
      · exact huv ⟨a, ⟨ha, a0⟩, rfl⟩
    obtain ⟨m, p, p', q, q', hm, e⟩ := Algebraic.exists_multiple hmem
    exact Algebraic.isAlgebraic_monomial hm e
  exact ⟨a₁, ha₁.1, a₂, ha₂.1, ha₁.2, ha₂.2, alg, Algebraic.isAlgebraic_of_forall Δ alg⟩

/-- **Section 1.6**, the example `f(z) = Σ z^{2^a 3^b}`: the numerator `1` is not divisible by `(1 - X_2)(1 - X_3)`; here with any two
variables and any field. -/
theorem one_not_divisible {σ K : Type*} [Field K] (i j : σ) :
    ¬ ((1 - X i) * (1 - X j) : MvPolynomial σ K) ∣ 1 := by
  rintro ⟨Q, h⟩
  have := congrArg (eval fun _ => (1 : K)) h
  simp at this

/-- **Section 14**: for one prime `p` the gap `|log(x/y)|` between two different powers `x = p^a`, `y = p^b` is at least the constant
`log p`. -/
theorem one_prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (h : p ^ a ≠ p ^ b) :
    Real.log p ≤ |Real.log (((p ^ a : ℕ) : ℝ) / ((p ^ b : ℕ) : ℝ))| ∧ 0 < Real.log p := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have lp : 0 < Real.log p := Real.log_pos p1
  have ne : (a : ℤ) - b ≠ 0 := by
    intro e
    exact h (by rw [show a = b by omega])
  have one : (1 : ℝ) ≤ |(a : ℝ) - b| := by exact_mod_cast Int.one_le_abs ne
  refine ⟨?_, lp⟩
  push_cast
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← sub_mul, abs_mul, abs_of_pos lp]
  nlinarith

end CandidateI.Sections
