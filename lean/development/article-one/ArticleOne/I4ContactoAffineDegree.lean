import ArticleOne.I4ContactoAffineIdeal
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto.AffineClassBasis
noncomputable section

theorem degreeSubstitution {R I J : Type} [CommSemiring R] (q : I → MvPolynomial J R)
    (degree : ∀ i, (q i).totalDegree ≤ 1) (P : MvPolynomial I R) :
    (aeval q P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [aeval_monomial]
  have h := totalDegree_mul (C (P.coeff e)) (e.prod fun i n => q i^n)
  rw [totalDegree_C,zero_add] at h
  refine h.trans ((totalDegree_finsetProd e.support _).trans ?_)
  have d : ∑ i ∈ e.support, (q i ^ e i).totalDegree ≤ ∑ i ∈ e.support, e i := by
    apply sum_le_sum
    intro i _
    exact (totalDegree_pow _ _).trans (mul_le_of_le_one_right (Nat.zero_le _) (degree i))
  refine d.trans ?_
  exact le_totalDegree he

variable {I : Type} [Fintype I] {f : I → Series} {α : K} {B : Finset I}
    (A : AffineClassBasis f α B)

theorem rowDegree (i : I) : (A.row i).totalDegree ≤ 1 := by
  unfold row
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun j _ => ?_))
  exact (totalDegree_mul _ _).trans (by simp)

theorem substituteDegree (P : MvPolynomial I K) :
    (A.substitute P).totalDegree ≤ P.totalDegree :=
  degreeSubstitution A.row A.rowDegree P

omit [Fintype I] in
theorem mappedIntegerDegree (P : MvPolynomial I ℤ) :
    (map (Int.castRingHom K) P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)
