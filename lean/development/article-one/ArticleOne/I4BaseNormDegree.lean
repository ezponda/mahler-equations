import ArticleOne.I4BaseSlice
noncomputable section
namespace I4Base.Norm
open MvPolynomial Finset
open scoped Classical
variable {σ R G : Type} [CommRing R] [DecidableEq G] {d : ℕ}

theorem prodDegree (f : G → MvPolynomial σ R) (h : ∀ i, (f i).totalDegree ≤ d)
    (s : Finset G) : (∏ i ∈ s, f i).totalDegree ≤ s.card*d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i) ih)

theorem sumDegree (f : G → MvPolynomial σ R) (h : ∀ i, (f i).totalDegree ≤ d)
    (s : Finset G) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i) ih)

variable [Fintype G]
theorem detDegree (M : Matrix G G (MvPolynomial σ R)) (h : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card G*d := by
  rw [Matrix.det_apply]
  apply sumDegree
  intro π
  refine le_trans ?_ (prodDegree (fun i => M (π i) i) (fun i => h (π i) i) univ)
  apply totalDegree_le_of_support_subset
  · intro a t
    rw [mem_support_iff,coeff_smul] at t
    exact mem_support_iff.mpr fun e => t (by rw [e,smul_zero])

variable [AddCommGroup G] [DecidableEq σ]
theorem bounds (χ : (σ →₀ ℕ) →+ G) {D N : MvPolynomial σ R}
    (hd : D.totalDegree ≤ d) (hn : N.totalDegree ≤ d) :
    (mat χ D).det.totalDegree ≤ Fintype.card G*d ∧
    (liftNum χ D N).totalDegree ≤ Fintype.card G*d := by
  have t (i j : G) : (mat χ D i j).totalDegree ≤ d := (sliceDeg χ (i-j) D).trans hd
  refine ⟨detDegree _ t,detDegree _ ?_⟩
  intro i j
  by_cases e : j = 0
  · subst j; simpa using hn
  · simpa [Matrix.updateCol_ne e] using t i j
end I4Base.Norm
