import CandidateI.FourExamples

/-!
# Remark `fourconditions` of Article I-R9: condition (c) and monomial factors

"Condition (c) does not change when an equation is multiplied by a monomial": the exponent
difference space is unchanged, `L(c X^s P) = L(P)` for `c ≠ 0` (`diffSpan_monomial_mul`), and
for a list `Σ_i L(c_i X^{s_i} P_i) = Σ_i L(P_i)` (`diffSpace_monomial_mul`).
-/

set_option autoImplicit false
open MvPolynomial

namespace CandidateI.FourExamples
noncomputable section

variable {σ K : Type*} [Field K]

/-- The support of `c X^s P` is the translate `s + supp P` (`c ≠ 0`). -/
theorem mem_support_monomial_mul (s : σ →₀ ℕ) {c : K} (hc : c ≠ 0) (P : MvPolynomial σ K)
    (x : σ →₀ ℕ) : x ∈ (monomial s c * P).support ↔ ∃ a ∈ P.support, x = s + a := by
  rw [MvPolynomial.mem_support_iff, coeff_monomial_mul']
  constructor
  · intro h
    by_cases hs : s ≤ x
    · rw [ite_eq_left hs] at h
      refine ⟨x - s, ?_, ?_⟩
      · rw [MvPolynomial.mem_support_iff]
        exact right_ne_zero_of_mul h
      · rw [add_tsub_cancel_of_le hs]
    · rw [ite_eq_right hs] at h
      exact absurd rfl h
  · rintro ⟨a, ha, rfl⟩
    rw [ite_eq_left le_self_add, add_tsub_cancel_left]
    exact mul_ne_zero hc (MvPolynomial.mem_support_iff.1 ha)

/-- **Remark `fourconditions`**: multiplying an operator by a nonzero monomial does not change
its exponent difference space. -/
theorem diffSpan_monomial_mul (s : σ →₀ ℕ) {c : K} (hc : c ≠ 0) (P : MvPolynomial σ K) :
    Width.diffSpan (monomial s c * P) = Width.diffSpan P := by
  classical
  have vadd (a b : σ →₀ ℕ) :
      Width.vec (s + a) - Width.vec (s + b) = Width.vec a - Width.vec b := by
    rw [vec_add, vec_add]
    abel
  apply le_antisymm
  · rw [Width.diffSpan, Width.diffSpan, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_support_monomial_mul s hc P x).1 hx
    obtain ⟨b, hb, rfl⟩ := (mem_support_monomial_mul s hc P y).1 hy
    rw [vadd]
    exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  · rw [Width.diffSpan, Width.diffSpan, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    exact Submodule.subset_span ⟨s + x, (mem_support_monomial_mul s hc P _).2 ⟨x, hx, rfl⟩,
      s + y, (mem_support_monomial_mul s hc P _).2 ⟨y, hy, rfl⟩, (vadd x y).symm⟩

/-- **Remark `fourconditions`**: condition (c) of a list is unchanged when each equation is
multiplied by a nonzero monomial. -/
theorem diffSpace_monomial_mul {I : Type*} (s : I → σ →₀ ℕ) {c : I → K} (hc : ∀ i, c i ≠ 0)
    (P : I → MvPolynomial σ K) :
    Width.diffSpace (fun i => monomial (s i) (c i) * P i) = Width.diffSpace P := by
  unfold Width.diffSpace
  exact iSup_congr fun i => diffSpan_monomial_mul (s i) (hc i) (P i)

end

end CandidateI.FourExamples
