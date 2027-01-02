import ArticleOne.I4BaseValuationBinomial

/-!
# Article I, proof of Corollary 1.1 (`valuation`): "these binomial products form a polynomial basis"

`I4Base.Valuation.binomialProduct k = ∏_p binom(X_p, k_p)`. Earlier modules prove that these products span; here they are linearly
independent, hence a basis.
-/

set_option autoImplicit false
open ArticleI MvPolynomial I4Base.Valuation

namespace CandidateI.Sections

variable {S : Alphabet}

/-- The products `∏_{p ∈ S} binom(X_p, k_p)` are linearly independent. -/
theorem binomialProduct_linearIndependent : LinearIndependent K (@binomialProduct S) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  obtain ⟨k₀, hk₀, hmin⟩ := l.support.exists_minimal (Finsupp.support_nonempty_iff.mpr hne)
  have h := congrArg (eval fun p => (k₀ p : K)) hl
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single k₀, map_zero, smul_eval, binomialProduct_eval] at h
  · simp only [Nat.choose_self, Nat.cast_one, Finset.prod_const_one, mul_one] at h
    exact Finsupp.mem_support_iff.mp hk₀ h
  · intro k hk ne
    rw [smul_eval, binomialProduct_eval]
    have : ∃ p : S, k₀ p < k p := by
      by_contra! le
      have hle : k ≤ k₀ := le
      exact ne (le_antisymm hle (hmin hk hle))
    obtain ⟨p, hp⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ p), mul_zero]
    rw [Nat.choose_eq_zero_of_lt hp, Nat.cast_zero]
  · intro h
    exact absurd hk₀ h

/-- **Proof of Corollary 1.1**: the binomial products form a basis of `K[X_p : p ∈ S]`. -/
noncomputable def binomialBasis : Module.Basis (S →₀ ℕ) K (MvPolynomial S K) :=
  Module.Basis.mk binomialProduct_linearIndependent binomialProduct_span.ge

theorem binomialBasis_apply (k : S →₀ ℕ) : binomialBasis k = binomialProduct k := by
  simp [binomialBasis]

end CandidateI.Sections
