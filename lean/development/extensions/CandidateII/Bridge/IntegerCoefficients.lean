import CandidateII.Bridge.Corollaries

/-!
# Article II, Corollaries 1.1 and 1.2: the series have integer coefficients

The article takes `U ∈ zℤ[[z]]` and `G_{c,e} ∈ zℤ[[z]]`. The formal corollaries speak of any formal solution with `f(0) = 0`; it is unique
(`II177.scalar_unique`). Here: if the weights have integer coefficients, that solution has integer coefficients.
-/

set_option autoImplicit false
open PowerSeries

namespace CandidateII.Bridge

variable {K : Type} [Field K] [CharZero K]

/-- Let `A`, `B` be polynomials with integer coefficients. The formal solution `f`, `f(0) = 0`, of
`f = z/(1-z)^b + A f(z^q) + B f(z^{qℓ})` has integer coefficients. -/
theorem integer_coefficients {q l : ℕ} [hp : Fact l.Prime] (hq : 2 ≤ q) (b : ℕ) (A B : Polynomial ℤ) {f : K⟦X⟧}
    (hf : II177.scalar q l b hq (A.map (Int.castRingHom K)) (B.map (Int.castRingHom K)) f) :
    ∃ g : ℤ⟦X⟧, coeff 0 g = 0 ∧ PowerSeries.map (Int.castRingHom K) g = f := by
  let φ := Int.castRingHom K
  have input : (X * ((1 - X) ^ b)⁻¹ : K⟦X⟧) = PowerSeries.map φ (X * (mk 1) ^ b) := by
    have h : ((1 - X : K⟦X⟧) ^ b)⁻¹ = PowerSeries.map φ ((mk 1) ^ b) := by
      rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
      have e : (1 - X : K⟦X⟧) = PowerSeries.map φ (1 - X) := by simp
      rw [e, ← map_pow, ← map_mul, ← mul_pow, mk_one_mul_one_sub_eq_one, one_pow, map_one]
    rw [h, map_mul, map_X]
  have key (n : ℕ) : coeff n f ∈ φ.range := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | pos
      · rw [hf.1]
        exact zero_mem _
      have step (P : Polynomial ℤ) (m : ℕ) (hm : 1 < m) (hm0 : m ≠ 0) :
          coeff n ((P.map φ).toPowerSeries * expand m hm0 f) ∈ φ.range := by
        rw [coeff_mul]
        refine sum_mem fun a ha => mul_mem ?_ ?_
        · rw [Polynomial.coeff_coe, Polynomial.coeff_map]
          exact ⟨_, rfl⟩
        · rw [coeff_expand]
          split_ifs
          · refine ih _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
            exact lt_of_le_of_lt (by omega : a.2 ≤ n) (lt_mul_of_one_lt_right pos hm)
          · exact zero_mem _
      rw [hf.2, map_add, map_add, input, coeff_map]
      exact add_mem ⟨_, rfl⟩ (add_mem (step A q hq _)
        (step B (q * l) (lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ hp.out.pos)) _))
  choose g hg using key
  refine ⟨mk g, ?_, ?_⟩
  · have h0 := hg 0
    rw [hf.1] at h0
    rw [coeff_mk]
    exact Int.cast_injective (α := K) (by simpa using h0)
  · ext n
    rw [coeff_map, coeff_mk]
    exact hg n

/-- **Corollary 1.1**: `U = z/(1-z) + (1-z) U(z^q) + U(z^{qℓ})` has a solution in `zℤ[[z]]`, and it is the only one in `K[[z]]` with
`U(0) = 0`. -/
theorem universal_integer {q l : ℕ} [Fact l.Prime] (hq : 2 ≤ q) :
    ∃ g : ℤ⟦X⟧, coeff 0 g = 0 ∧ ∀ f : K⟦X⟧, II177.scalar q l 1 hq (1 - Polynomial.X) 1 f ↔ f = PowerSeries.map (Int.castRingHom K) g := by
  obtain ⟨f, hf⟩ := exists_universal (K := K) (l := l) hq
  obtain ⟨g, h0, hg⟩ := integer_coefficients hq 1 (1 - Polynomial.X) 1 (f := f) (by simpa using hf)
  refine ⟨g, h0, fun f' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hg]
    exact II177.scalar_unique _ _ _ _ _ _ _ _ h hf
  · rw [h, hg]
    exact hf

/-- **Corollary 1.2**: for `c, e ≥ 1` with `(c,6) = 1` the equation of `G_{c,e}` has a solution in `zℤ[[z]]`, and it is the only one in
`K[[z]]` with constant term zero. -/
theorem family_integer (c : II177.Sites) (e : II177.Exponents) :
    ∃ g : ℤ⟦X⟧, coeff 0 g = 0 ∧ ∀ f : K⟦X⟧, II177.scalar 2 3 e.val (by decide)
      ((1 + 2 * Polynomial.X) * (∑ r ∈ Finset.range c.val, (Polynomial.X : Polynomial K) ^ r) ^ 2) (1 + Polynomial.X ^ c.val) f ↔
        f = PowerSeries.map (Int.castRingHom K) g := by
  obtain ⟨f, hf⟩ := exists_family (K := K) c e
  obtain ⟨g, h0, hg⟩ := integer_coefficients (q := 2) (l := 3) (by decide) e.val
    ((1 + 2 * Polynomial.X) * (∑ r ∈ Finset.range c.val, (Polynomial.X : Polynomial ℤ) ^ r) ^ 2) (1 + Polynomial.X ^ c.val) (f := f)
    (by simpa [Polynomial.map_sum] using hf)
  refine ⟨g, h0, fun f' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hg]
    exact II177.scalar_unique _ _ _ _ _ _ _ _ h hf
  · rw [h, hg]
    exact hf

end CandidateII.Bridge
