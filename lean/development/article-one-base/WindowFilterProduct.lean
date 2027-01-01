import WindowFixedFilters

/-! The actual expanded integer filter and its nonzero constant term. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Polynomial
variable {π : Type}

def combinedWindowFilter (positions : Finset π) (H : π → ℕ) (P : π → Polynomial ℤ) :
    Polynomial K :=
  ∏ j ∈ positions, boxPolynomial (P j) (H j)

theorem combinedWindowFilter_integral (positions : Finset π) (H : π → ℕ) (P : π → Polynomial ℤ) :
    integerFilter (combinedWindowFilter positions H P) := by
  let W : Polynomial ℤ := ∏ j ∈ positions, expand ℤ (H j) (P j)
  have read : combinedWindowFilter positions H P = W.map (Int.castRingHom K) := by
    change (∏ j ∈ positions, boxPolynomial (P j) (H j)) =
      (Polynomial.mapRingHom (Int.castRingHom K)) W
    rw [show W = _ from rfl,map_prod]
    apply prod_congr rfl
    intro j _
    rw [boxPolynomial]
    exact Polynomial.map_expand.symm
  intro n
  exact ⟨W.coeff n,by rw [read,Polynomial.coeff_map]; rfl⟩

/-- All labelled positions contribute their constant coefficient once,
including multiple positions of identical dilation. -/
theorem combinedWindowFilter_const (positions : Finset π) (H : π → ℕ)
    (P : π → Polynomial ℤ) (positive : ∀ j ∈ positions, 0 < H j) :
    (combinedWindowFilter positions H P).coeff 0 =
      ((∏ j ∈ positions, (P j).coeff 0 : ℤ) : K) := by
  have eq (j : π) (hj : j ∈ positions) :
      (boxPolynomial (P j) (H j)).coeff 0 = ((P j).coeff 0 : K) := by
    rw [boxPolynomial,Polynomial.coeff_expand (positive j hj),if_pos (dvd_zero _),
      Nat.zero_div,Polynomial.coeff_map]
    rfl
  change (∏ j ∈ positions, boxPolynomial (P j) (H j)).coeff 0 = _
  calc
    _ = (Polynomial.evalRingHom (0:K)) (∏ j ∈ positions, boxPolynomial (P j) (H j)) :=
      Polynomial.coeff_zero_eq_eval_zero _
    _ = _ := by
      rw [map_prod,Int.cast_prod]
      apply prod_congr rfl
      intro j hj
      exact (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (eq j hj)

theorem combinedWindowFilter_const_ne_zero (positions : Finset π) (H : π → ℕ)
    (P : π → Polynomial ℤ) (positive : ∀ j ∈ positions, 0 < H j)
    (coeffPositive : ∀ j ∈ positions, 0 < (P j).coeff 0) :
    (combinedWindowFilter positions H P).coeff 0 ≠ 0 := by
  rw [combinedWindowFilter_const positions H P positive]
  exact_mod_cast (Finset.prod_pos coeffPositive).ne'

end ArticleI.Manuscript
