import ArticleIFrozen
noncomputable section
namespace I4Base.Norm
open MvPolynomial Finset
open scoped Classical
variable {σ R G : Type} [CommRing R] [DecidableEq σ]

def slice [DecidableEq G] (χ : (σ →₀ ℕ) → G) (g : G) (D : MvPolynomial σ R) :=
  ∑ a ∈ D.support, if χ a = g then monomial a (D.coeff a) else 0

theorem sliceCoeff (χ : (σ →₀ ℕ) → G) [DecidableEq G] (g : G)
    (D : MvPolynomial σ R) (a : σ →₀ ℕ) :
    (slice χ g D).coeff a = if χ a = g then D.coeff a else 0 := by
  classical
  unfold slice
  rw [coeff_sum,sum_eq_single a]
  · split <;> simp_all
  · intro b _ h
    split <;> simp [coeff_monomial,h,h.symm]
  · intro h
    have e := not_ne_iff.mp (mt mem_support_iff.mpr h)
    simp [e]

theorem sliceDeg [DecidableEq G] (χ : (σ →₀ ℕ) → G) (g : G) (D : MvPolynomial σ R) :
    (slice χ g D).totalDegree ≤ D.totalDegree := by
  apply totalDegree_le_of_support_subset
  intro a t
  rw [mem_support_iff,sliceCoeff] at t
  exact mem_support_iff.mpr (by split at t <;> simp_all)

variable [AddCommGroup G] [DecidableEq G] [Fintype G]
def mat (χ : (σ →₀ ℕ) →+ G) (D : MvPolynomial σ R) : Matrix G G (MvPolynomial σ R) :=
  Matrix.of fun i j => slice χ (i-j) D

theorem rowSum (χ : (σ →₀ ℕ) →+ G) (D : MvPolynomial σ R) (i : G) :
    ∑ j, mat χ D i j = D := by
  ext a
  rw [coeff_sum]
  simp only [mat,Matrix.of_apply,sliceCoeff]
  rw [sum_eq_single (i-χ a)]
  · simp
  · intro j _ h
    exact if_neg fun e => h (by rw [e]; abel)
  · simp

def liftNum (χ : (σ →₀ ℕ) →+ G) (D N : MvPolynomial σ R) :=
  ((mat χ D).updateCol 0 (fun _ => N)).det

theorem divisible (χ : (σ →₀ ℕ) →+ G) (D : MvPolynomial σ R) :
    (mat χ D).det = D * liftNum χ D 1 := by
  have t := Matrix.det_updateCol_sum (mat χ D) 0 (fun _ => 1)
  simp only [one_smul,rowSum] at t
  rw [← t,liftNum,← Matrix.det_updateCol_smul]
  simp [Pi.smul_def]

theorem numerator (χ : (σ →₀ ℕ) →+ G) (D N : MvPolynomial σ R) :
    liftNum χ D N = N * liftNum χ D 1 := by
  unfold liftNum
  rw [← Matrix.det_updateCol_smul]
  simp [Pi.smul_def]

theorem normalized (χ : (σ →₀ ℕ) →+ G) (D : MvPolynomial σ R) (h : D.coeff 0 = 1) :
    (mat χ D).det.coeff 0 = 1 := by
  have e : (constantCoeff : MvPolynomial σ R →+* R).mapMatrix (mat χ D) = 1 := by
    ext i j
    change (mat χ D i j).coeff 0 = _
    simp [mat,sliceCoeff,h,Matrix.one_apply,eq_comm (a := (0:G)),sub_eq_zero]
  rw [← constantCoeff_eq,RingHom.map_det,e,Matrix.det_one]
end I4Base.Norm
