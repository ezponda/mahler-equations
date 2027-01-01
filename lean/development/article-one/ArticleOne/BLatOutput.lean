import ArticleOne.BReduceCoeff
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {J : Type} {m H G : ℕ} {α : K}

theorem residue_coeff (P : MvPolynomial J (Polynomial K)) (s : J →₀ ℕ) :
    (residue m α P).coeff s = P.coeff s %ₘ (Polynomial.X^m-Polynomial.C α) := by
  rw [residue,coeff_sum]
  by_cases h : s ∈ P.support
  · rw [Finset.sum_eq_single_of_mem s h,coeff_monomial,ite_eq_left rfl]
    intro t _ ne; simp [coeff_monomial,ne]
  rw [Finset.sum_eq_zero,show P.coeff s = 0 from Classical.byContradiction (fun ne => h (mem_support_iff.mpr ne))]
  · simp
  intro t ht
  have ne : t ≠ s := by rintro rfl; contradiction
  simp [coeff_monomial,ne]

theorem joint_split (hm : 0 < m) (ha : α ≠ 0) (U W V : MvPolynomial J (Polynomial K)) (q : K) :
    joint m α q U W V = C (Polynomial.C q)*residue m α U - residue m α (W*V) := by
  apply sub_eq_zero.mp
  apply short_injective hm ha
  · intro s
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
      coeff_C_mul]
    apply (Polynomial.natDegree_sub_le _ _).trans_lt
    apply max_lt (residue_short hm _ _)
    apply (Polynomial.natDegree_sub_le _ _).trans_lt
    exact max_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt (residue_short hm _ _))
      (residue_short hm _ _)
  intro r hr
  simp only [joint,map_sub,residue_eval hr,map_mul,sub_self]

def outputBox (L : Lattice α) (m G H U V : ℕ) :=
  (L.box ((H+1)*(L.cost^(H/m)*U) + (G+1)*(L.cost^(G/m)*V))).image
    (fun z => z / (L.b : K)^(G/m))

theorem output_mem (L : Lattice α) (hm : 0 < m) (ha : α ≠ 0) (le : G ≤ H)
    (U W V : MvPolynomial J (Polynomial K)) {A B : ℕ}
    (hu : ∀ s, (U.coeff s).natDegree ≤ H) (hv : ∀ s, ((W*V).coeff s).natDegree ≤ G)
    (bu : ∀ s i, L.bounded A ((U.coeff s).coeff i))
    (bv : ∀ s i, L.bounded B (((W*V).coeff s).coeff i)) (s : J →₀ ℕ) (n : ℕ) :
    ((joint m α ((L.b : K)^(H/m-G/m)) U W V).coeff s).coeff n ∈ outputBox L m G H A B := by
  rw [joint_split hm ha,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_C_mul,
    Polynomial.coeff_sub,Polynomial.coeff_C_mul,residue_coeff,residue_coeff]
  have h := L.sub (reduced_bound L hm ha _ (hu s) (bu s) n)
    (reduced_bound L hm ha _ (hv s) (bv s) n)
  refine Finset.mem_image.mpr ⟨_,L.mem_box h,?_⟩
  have nz : (L.b : K) ≠ 0 := Nat.cast_ne_zero.mpr L.pos.ne'
  apply (div_eq_iff (pow_ne_zero _ nz)).mpr
  rw [mul_comm _ ((L.b : K)^(G/m)),mul_sub,← mul_assoc,← pow_add,
    Nat.add_sub_of_le (Nat.div_le_div_right le)]
end I6B
