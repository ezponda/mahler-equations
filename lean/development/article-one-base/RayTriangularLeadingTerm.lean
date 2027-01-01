import RayAffineGradient
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! A semilinear affine substitution whose coordinate images have the
corresponding leading variables preserves the leading exponent. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators MonomialOrder

set_option autoImplicit false
set_option maxHeartbeats 3700000

theorem rayLeadingTermOfSubstitution {I F : Type} [Fintype I] [Field F]
    (m : MonomialOrder I) (σ : F →+* F) (v : I → MvPolynomial I F)
    (lead : ∀ i, m.degree (v i) = Finsupp.single i 1)
    (r : I → F) (lc : ∀ i, m.leadingCoeff (v i) = r i) (rn : ∀ i, r i ≠ 0)
    (P : MvPolynomial I F) (pn : P ≠ 0) :
    let T := eval₂Hom (C.comp σ) v
    m.degree (T P) = m.degree P ∧
      m.leadingCoeff (T P) = σ (m.leadingCoeff P) * ∏ i, r i ^ (m.degree P) i := by
  classical
  dsimp only
  let T := eval₂Hom (C.comp σ) v
  have nv (i : I) : v i ≠ 0 := by
    intro eq
    apply rn i
    rw [← lc i, eq, m.leadingCoeff_zero]
  have mono (d : I →₀ ℕ) (c : F) (cn : c ≠ 0) :
      m.degree (T (monomial d c)) = d ∧
        m.leadingCoeff (T (monomial d c)) = σ c * ∏ i, r i ^ d i := by
    change m.degree (eval₂Hom (C.comp σ) v (monomial d c)) = d ∧ _
    have cp : C (σ c) ≠ (0 : MvPolynomial I F) := by simp [cn]
    have pp : (∏ i, (v i) ^ d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nv i))
    have de (i : I) : m.degree (v i ^ d i) = Finsupp.single i (d i) := by
      rw [m.degree_pow (v i) (d i), lead]
      ext j
      by_cases eq : i = j <;> simp [eq]
    rw [show T (monomial d c) = C (σ c) * ∏ i, v i ^ d i by
      unfold T; rw [eval₂Hom_monomial, RingHom.comp_apply,
        Finsupp.prod_fintype _ _ (fun j => pow_zero (v j))]]
    refine ⟨?_, ?_⟩
    · rw [m.degree_mul cp pp, m.degree_C, zero_add,
        m.degree_prod (fun i _ => pow_ne_zero _ (nv i)), Finset.sum_congr rfl (fun i _ => de i),
        Finsupp.univ_sum_single]
    · rw [m.leadingCoeff_mul, m.leadingCoeff_C]
      congr 1
      rw [m.leadingCoeff_prod_of_mem_nonZeroDivisors]
      · exact Finset.prod_congr rfl fun i _ => by
          rw [m.leadingCoeff_pow_of_pow_leadingCoeff_ne_zero, lc]
          simpa only [lc] using pow_ne_zero (d i) (rn i)
      · intro i _
        exact mem_nonZeroDivisors_iff_ne_zero.mpr
          ((m.leadingCoeff_eq_zero_iff).not.mpr (pow_ne_zero _ (nv i)))
  let d := m.degree P
  have dmem : d ∈ P.support := m.degree_mem_support pn
  have dn : P.coeff d ≠ 0 := mem_support_iff.mp dmem
  have coeff (T₁ : MvPolynomial I F) (k : I →₀ ℕ) :
      (T T₁).coeff k = ∑ a ∈ T₁.support, (T (monomial a (T₁.coeff a))).coeff k := by
    conv_lhs => rw [as_sum T₁]
    simp only [map_sum, coeff_sum]
  have degBound : m.degree (T P) ≼[m] d := by
    rw [show T P = ∑ a ∈ P.support, T (monomial a (P.coeff a)) by
      conv_lhs => rw [as_sum P]
      rw [map_sum]]
    apply m.degree_sum_le.trans
    apply Finset.sup_le
    intro a ha
    rw [(mono a _ (mem_support_iff.mp ha)).1]
    exact m.le_degree ha
  have lc' : (T P).coeff d = σ (P.coeff d) * ∏ i, r i ^ d i := by
    rw [coeff, Finset.sum_eq_single d]
    · have h := mono d _ dn
      simpa only [MonomialOrder.leadingCoeff, h.1] using h.2
    · intro a ha ne
      apply m.coeff_eq_zero_of_lt
      rw [(mono a _ (mem_support_iff.mp ha)).1]
      exact lt_of_le_of_ne (m.le_degree ha) (fun h => ne (m.toSyn.injective h))
    · intro no
      exact False.elim (no dmem)
  have cne : (T P).coeff d ≠ 0 := by
    rw [lc']
    exact mul_ne_zero ((map_ne_zero σ).mpr dn) (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (rn i)))
  have eq : m.degree (T P) = d := m.toSyn.injective (le_antisymm degBound (m.le_degree (mem_support_iff.mpr cne)))
  change m.degree (T P) = m.degree P ∧ m.leadingCoeff (T P) = _
  refine ⟨eq, ?_⟩
  change (T P).coeff (m.degree (T P)) = _
  rw [eq]
  exact lc'

end ArticleI.Manuscript
