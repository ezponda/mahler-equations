import ArticleOne.BOutput
noncomputable section
namespace I6B
open ArticleI MvPolynomial Elim
open scoped Classical
variable {I J : Type} [Fintype J] {u d : ℕ}

theorem multiple_degree (P : MvPolynomial I K) (A : I → J → K) (B : I → Polynomial K)
    (a L u : ℕ) : (multiple P A B a L u).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro s hs
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hs)
  apply Finset.sum_le_sum
  intro i _
  have E : (rowPoly A B a L i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    rw [totalDegree_C]
    apply max_le (by decide)
    apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,totalDegree_X]
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ E).trans (Nat.mul_one _).le)

omit [Fintype J] in
theorem residue_degree (m : ℕ) (α : K) (P : MvPolynomial J (Polynomial K)) :
    (residue m α P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro s hs
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hs)

omit [Fintype J] in
theorem joint_degree (m : ℕ) (α q : K) {U W V : MvPolynomial J (Polynomial K)}
    (hu : U.totalDegree ≤ d) (hw : W.totalDegree ≤ u) (hv : V.totalDegree ≤ d-u)
    (le : u ≤ d) : (joint m α q U W V).totalDegree ≤ d := by
  apply (residue_degree _ _ _).trans
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    rwa [totalDegree_C,zero_add]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add hw hv).trans (Nat.add_sub_of_le le).le)
end I6B
