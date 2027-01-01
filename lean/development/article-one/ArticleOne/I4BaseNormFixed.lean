import ArticleOne.I4BaseSlice
noncomputable section
namespace I4Base.Norm
open MvPolynomial Finset
open scoped Classical
variable {σ R G : Type} [CommRing R] [DecidableEq σ] [AddCommGroup G]
    [DecidableEq G] (χ : (σ →₀ ℕ) →+ G)

def Pure (P : MvPolynomial σ R) (g : G) := ∀ a, P.coeff a ≠ 0 → χ a = g

theorem pureMul {P Q : MvPolynomial σ R} {g h : G} (p : Pure χ P g) (q : Pure χ Q h) :
    Pure χ (P*Q) (g+h) := by
  intro a t
  rw [coeff_mul] at t
  obtain ⟨x,hx,e⟩ := exists_ne_zero_of_sum_ne_zero t
  rw [← HasAntidiagonal.mem_antidiagonal.mp hx,map_add,p _ (left_ne_zero_of_mul e),
    q _ (right_ne_zero_of_mul e)]

theorem pureProd (P : G → MvPolynomial σ R) (g : G → G) (p : ∀ i, Pure χ (P i) (g i))
    (s : Finset G) : Pure χ (∏ i ∈ s, P i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    intro a t
    by_cases h : a = 0
    · simp [h]
    · simp [coeff_one,Ne.symm h] at t
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact pureMul χ (p i) ih

theorem invariant [Fintype G] (D : MvPolynomial σ R) :
    Pure χ (mat χ D).det 0 := by
  intro a t
  rw [Matrix.det_apply,coeff_sum] at t
  obtain ⟨π,_,h⟩ := exists_ne_zero_of_sum_ne_zero t
  rw [coeff_smul] at h
  have p (i : G) : Pure χ (mat χ D (π i) i) (π i-i) := by
    intro b hb
    simp only [mat,Matrix.of_apply,sliceCoeff] at hb
    split at hb <;> simp_all
  have e := pureProd χ _ _ p univ a (fun z => h (by rw [z,smul_zero]))
  rw [sum_sub_distrib,show ∑ x, π x = ∑ x : G, x from Equiv.sum_comp π id] at e
  simpa using e
end I4Base.Norm
