import ArticleOne.BColumns
noncomputable section
namespace I6B.Elim
open ArticleI MvPolynomial
open scoped Classical
variable {a r k d H l m : ℕ}

def pol (c : Fin (H+1) × Mon m l → K) : MvPolynomial (Fin m) (Polynomial K) :=
  ∑ p, monomial (expVec p.2) (Polynomial.C (c p) * Polynomial.X^p.1.val)

theorem read_pol (c : Fin (H+1) × Mon m l → K) (p : Fin (H+1) × Mon m l) :
    ((pol c).coeff (expVec p.2)).coeff p.1.val = c p := by
  rw [pol,coeff_sum,Polynomial.finsetSum_coeff,Finset.sum_eq_single p]
  · simp [coeff_monomial]
  · intro q _ ne
    rw [coeff_monomial]
    split
    · rename_i e
      rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right (show p.1.val ≠ q.1.val from
        fun z => ne (Prod.ext (Fin.ext z.symm) (exp_inj e)))]
    · simp
  simp

theorem pol_degree (c : Fin (H+1) × Mon m l → K) :
    (pol c).totalDegree ≤ l ∧ ∀ s, ((pol c).coeff s).natDegree ≤ H := by
  constructor
  · apply totalDegree_finsetSum_le
    intro p _
    apply (totalDegree_monomial_le _ _).trans
    change Finsupp.degree (expVec p.2) ≤ l
    exact (Nat.le_add_left _ _).trans (exp_sum p.2).le
  intro s
  rw [pol,coeff_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro p _
  rw [coeff_monomial]
  split
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    rw [Polynomial.natDegree_X_pow]
    exact Nat.le_of_lt_succ p.1.isLt
  simp

theorem bounded_kernel (hr : 0 < r) (hd : 0 < d) (hk : k = 2*(a+r))
    (A : Col r k d H → Row a r k d H → K) :
    ∃ B : MvPolynomial (Fin (L r k)) (Polynomial K),
      B ≠ 0 ∧ B.totalDegree ≤ ell r k d ∧ (∀ s, (B.coeff s).natDegree ≤ H) ∧
      ∑ i, ((B.coeff (expVec i.2)).coeff i.1.val) • A i = 0 := by
  obtain ⟨c,⟨p,hp⟩,eq⟩ := dependence hr hd hk A
  refine ⟨pol c,?_,(pol_degree c).1,(pol_degree c).2,?_⟩
  · intro z
    apply hp
    rw [← read_pol c p,z]
    simp
  simpa only [read_pol] using eq
end I6B.Elim
