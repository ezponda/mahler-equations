import RayMinimalLeadingEigen

/-! The leading-variable hypotheses for the graded lexicographic
order follow from upper triangularity and a nonzero diagonal. -/
namespace ArticleI.Manuscript

open MvPolynomial MonomialOrder
open scoped BigOperators MonomialOrder

set_option autoImplicit false
set_option maxHeartbeats 3700000

theorem rayTriangularCoordinate {K F S : Type} [Field K] [Field F] [Fintype S] [LinearOrder S]
    (j : K →+* F) (B : Matrix S S K) (b : S → F)
    (triangular : ∀ i k, k < i → B i k = 0) (diagonal : ∀ i, B i i ≠ 0) (i : S) :
    let v := C (b i) + ∑ k, C ((B.map j) i k) * X k
    degLex.degree v = Finsupp.single i 1 ∧ degLex.leadingCoeff v = j (B i i) := by
  classical
  dsimp only
  let m : MonomialOrder S := degLex
  let d := Finsupp.single i (1 : ℕ)
  let t (k : S) := C ((B.map j) i k) * X k
  let r := C (b i) + ∑ k ∈ Finset.univ.erase i, t k
  have dz : m.toSyn 0 ≤ m.toSyn d := by
    rw [map_zero]
    exact m.zero_le _
  have dpos : 0 ≺[m] d :=
    lt_of_le_of_ne dz (fun e => by
      have eq := m.toSyn.injective e
      exact (Finsupp.single_ne_zero.mpr one_ne_zero) eq.symm)
  have tsmall (k : S) (hk : k ∈ Finset.univ.erase i) : m.degree (t k) ≺[m] d := by
    have ne := Finset.ne_of_mem_erase hk
    by_cases h : k < i
    · have eq : t k = 0 := by simp [t, triangular _ _ h]
      simpa only [eq, m.degree_zero] using dpos
    · have ki : i < k := lt_of_le_of_ne (le_of_not_gt h) ne.symm
      apply lt_of_le_of_lt m.degree_mul_le
      rw [m.degree_C, zero_add, m.degree_X]
      exact degLex_single_lt_iff.mpr ki
  have rsmall : m.degree r ≺[m] d := by
    apply lt_of_le_of_lt m.degree_add_le
    change max (m.toSyn (m.degree (C (b i))))
      (m.toSyn (m.degree (∑ k ∈ Finset.univ.erase i, t k))) < m.toSyn d
    rw [m.degree_C, max_lt_iff]
    refine ⟨dpos, m.degree_sum_le.trans_lt ?_⟩
    exact (Finset.sup_lt_iff (show ⊥ < m.toSyn d by simpa only [bot_eq_zero, map_zero] using dpos)).mpr tsmall
  have ineq : C ((B.map j) i i) ≠ (0 : MvPolynomial S F) := by simp [diagonal i]
  have tdeg : m.degree (t i) = d := by
    rw [show t i = C ((B.map j) i i) * X i from rfl, m.degree_mul ineq (X_ne_zero i),
      m.degree_C, zero_add, m.degree_X]
  have leading : m.leadingCoeff (t i) = j (B i i) := by
    change m.leadingCoeff (C ((B.map j) i i) * X i) = _
    rw [m.leadingCoeff_mul, m.leadingCoeff_C, m.leadingCoeff_X, mul_one, Matrix.map_apply]
  have expand : C (b i) + ∑ k, t k = t i + r := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    unfold r
    abel
  change m.degree (C (b i) + ∑ k, t k) = d ∧ m.leadingCoeff (C (b i) + ∑ k, t k) = _
  rw [expand]
  rw [← tdeg] at rsmall
  exact ⟨(m.degree_add_of_lt rsmall).trans tdeg, (m.leadingCoeff_add_of_lt rsmall).trans leading⟩

end ArticleI.Manuscript
