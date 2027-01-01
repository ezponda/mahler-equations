import RayAuxiliaryNorm
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A common denominator clears a multivariate polynomial at the
total-degree cutoff, irrespective of how many coefficients occur. -/

namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem rayClearedMvPolynomial_expansion {L I : Type} [Field L]
    (P : MvPolynomial I L) (x : I → L) (D c : L) (H : ℕ) (degree : P.totalDegree ≤ H) :
    D^H * (c * eval x P) =
      ∑ a ∈ P.support, (c * P.coeff a) * D^(H - a.sum (fun _ e => e)) *
        ∏ i ∈ a.support, (D * x i)^a i := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have within : a.sum (fun _ e => e) ≤ H := (le_totalDegree ha).trans degree
  have power : D^(H - a.sum (fun _ e => e)) * (∏ i ∈ a.support, D^a i) = D^H := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    exact Nat.sub_add_cancel within
  rw [eval_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  calc
    _ = (c * P.coeff a) * (D^H * ∏ i ∈ a.support, x i ^ a i) := by ac_rfl
    _ = _ := by rw [← power]; ac_rfl

theorem rayClearedMvPolynomial_integral {L I : Type} [Field L] [CharZero L]
    (P : MvPolynomial I L) (x : I → L) (D c : L) (H : ℕ) (degree : P.totalDegree ≤ H)
    (dInt : IsIntegral ℤ D) (scaled : ∀ i, IsIntegral ℤ (D * x i))
    (coeff : ∀ a, IsIntegral ℤ (c * P.coeff a)) :
    IsIntegral ℤ (D^H * (c * eval x P)) := by
  rw [rayClearedMvPolynomial_expansion P x D c H degree]
  apply IsIntegral.sum
  intro u _
  apply ((coeff u).mul (dInt.pow _)).mul
  exact IsIntegral.prod _ fun i _ => (scaled i).pow _

/-- Under any fixed embedding the conjugate bound uses only the
degree cutoff and the sum of the scaled coefficient norms. -/
theorem rayClearedMvPolynomial_norm {L I : Type} [Field L]
    (P : MvPolynomial I L) (x : I → L) (D c : L) (H : ℕ) (degree : P.totalDegree ≤ H)
    (σ : L →+* ℂ) {B : ℝ} (hB : 0 ≤ B)
    (dNorm : ‖σ D‖ ≤ B) (scaled : ∀ i, ‖σ (D * x i)‖ ≤ B) :
    ‖σ (D^H * (c * eval x P))‖ ≤ (∑ a ∈ P.support, ‖σ (c * P.coeff a)‖) * B^H := by
  classical
  rw [rayClearedMvPolynomial_expansion P x D c H degree, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  have within : u.sum (fun _ e => e) ≤ H := (le_totalDegree hu).trans degree
  have product : (∏ i ∈ u.support, ‖σ (D * x i)‖^u i) ≤
      ∏ i ∈ u.support, B^u i :=
    Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (scaled i) _)
  have scalar : ‖σ (c * P.coeff u)‖ * ‖σ D‖^(H-u.sum (fun _ e => e)) ≤
      ‖σ (c * P.coeff u)‖ * B^(H-u.sum (fun _ e => e)) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dNorm _) (norm_nonneg _)
  calc
    _ = (‖σ (c * P.coeff u)‖ * ‖σ D‖^(H-u.sum (fun _ e => e))) *
        ∏ i ∈ u.support, ‖σ (D*x i)‖^u i := by
      simp only [map_mul, map_pow, map_prod, norm_mul, norm_pow, norm_prod]
    _ ≤ (‖σ (c * P.coeff u)‖ * B^(H-u.sum (fun _ e => e))) *
        ∏ i ∈ u.support, B^u i :=
      mul_le_mul scalar product (Finset.prod_nonneg (fun _ _ => pow_nonneg (norm_nonneg _) _))
        (mul_nonneg (norm_nonneg _) (pow_nonneg hB _))
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, mul_assoc, ← pow_add]
      show _ * B^((H-u.sum (fun _ e => e)) + u.sum (fun _ e => e)) = _
      rw [Nat.sub_add_cancel within]

/-- The matrix and orbit coordinates can have separate clearings.
The two degree cutoffs are retained in the evaluated expression. -/
theorem rayClearedBidegree_integral {L Y Z : Type} [Field L] [CharZero L]
    (P : MvPolynomial Y (MvPolynomial Z L)) (x : Y → L) (y : Z → L)
    (D E c : L) (m H : ℕ) (matrix : P.totalDegree ≤ m)
    (orbit : ∀ a, (P.coeff a).totalDegree ≤ H)
    (dInt : IsIntegral ℤ D) (eInt : IsIntegral ℤ E)
    (dx : ∀ i, IsIntegral ℤ (D * x i)) (ey : ∀ i, IsIntegral ℤ (E * y i))
    (coeff : ∀ a b, IsIntegral ℤ (c * (P.coeff a).coeff b)) :
    IsIntegral ℤ (D^m * (E^H * (c * eval₂ (eval y) x P))) := by
  let Q := MvPolynomial.map (eval y) P
  have deg : Q.totalDegree ≤ m := by
    rw [totalDegree, Finset.sup_le_iff]
    intro u hu
    exact (le_totalDegree ((support_map_subset (eval y) P) hu)).trans matrix
  have scaled (a : Y →₀ ℕ) : IsIntegral ℤ ((E^H*c) * Q.coeff a) := by
    rw [show Q.coeff a = eval y (P.coeff a) from coeff_map _ _ _]
    rw [mul_assoc]
    exact rayClearedMvPolynomial_integral _ y E c H (orbit a) eInt ey (coeff a)
  rw [← eval_map, ← mul_assoc (E^H) c]
  exact rayClearedMvPolynomial_integral Q x D (E^H*c) m deg dInt dx scaled

theorem rayClearedBidegree_norm {L Y Z : Type} [Field L]
    (P : MvPolynomial Y (MvPolynomial Z L)) (x : Y → L) (y : Z → L)
    (D E c : L) (m H : ℕ) (matrix : P.totalDegree ≤ m)
    (orbit : ∀ a, (P.coeff a).totalDegree ≤ H)
    (σ : L →+* ℂ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (dNorm : ‖σ D‖ ≤ A) (eNorm : ‖σ E‖ ≤ B)
    (dx : ∀ i, ‖σ (D * x i)‖ ≤ A) (ey : ∀ i, ‖σ (E * y i)‖ ≤ B) :
    ‖σ (D^m * (E^H * (c * eval₂ (eval y) x P)))‖ ≤
      (∑ a ∈ P.support, ∑ b ∈ (P.coeff a).support, ‖σ (c * (P.coeff a).coeff b)‖) *
        (A^m * B^H) := by
  classical
  let Q := MvPolynomial.map (eval y) P
  let term (a : Y →₀ ℕ) := ∑ b ∈ (P.coeff a).support, ‖σ (c * (P.coeff a).coeff b)‖
  have deg : Q.totalDegree ≤ m := by
    rw [totalDegree, Finset.sup_le_iff]
    intro u hu
    exact (le_totalDegree ((support_map_subset (eval y) P) hu)).trans matrix
  have coeff (a : Y →₀ ℕ) : ‖σ ((E^H*c) * Q.coeff a)‖ ≤ term a * B^H := by
    rw [show Q.coeff a = eval y (P.coeff a) from coeff_map _ _ _, mul_assoc]
    exact rayClearedMvPolynomial_norm _ y E c H (orbit a) σ hB eNorm ey
  rw [← eval_map, ← mul_assoc (E^H) c]
  refine (rayClearedMvPolynomial_norm Q x D (E^H*c) m deg σ hA dNorm dx).trans ?_
  calc
    _ ≤ (∑ a ∈ Q.support, term a * B^H) * A^m :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun u _ => coeff u) (pow_nonneg hA _)
    _ ≤ (∑ a ∈ P.support, term a * B^H) * A^m :=
      mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _) fun u _ _ =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hB _))
        (pow_nonneg hA _)
    _ = _ := by rw [← Finset.sum_mul]; ac_rfl

/-- The nonzero auxiliary evaluation is bounded below at the
prescribed embedding. The constant depends only on the chosen
polynomial and coefficient clearing; the two height scales remain
in the denominator with their respective degree cutoffs. -/
theorem rayClearedBidegree_lower {L Y Z : Type} [Field L] [NumberField L]
    (P : MvPolynomial Y (MvPolynomial Z L)) (c : L) (hc : c ≠ 0)
    (m H : ℕ) (matrix : P.totalDegree ≤ m) (orbit : ∀ a, (P.coeff a).totalDegree ≤ H)
    (coeff : ∀ a b, IsIntegral ℤ (c * (P.coeff a).coeff b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Y → L) (y : Z → L) (D E : L), D ≠ 0 → E ≠ 0 →
      IsIntegral ℤ D → IsIntegral ℤ E →
      (∀ i, IsIntegral ℤ (D * x i)) → (∀ i, IsIntegral ℤ (E * y i)) →
      ∀ (A B : ℝ), 0 < A → 0 < B →
      (∀ τ : L →ₐ[ℚ] ℂ, ‖τ D‖ ≤ A ∧ ∀ i, ‖τ (D * x i)‖ ≤ A) →
      (∀ τ : L →ₐ[ℚ] ℂ, ‖τ E‖ ≤ B ∧ ∀ i, ‖τ (E * y i)‖ ≤ B) →
      eval₂ (eval y) x P ≠ 0 →
      ∀ σ : L →ₐ[ℚ] ℂ, 1 / (C * (A^m * B^H) ^ Module.finrank ℚ L) ≤
        ‖σ (eval₂ (eval y) x P)‖ := by
  classical
  let e (τ : L →ₐ[ℚ] ℂ) := ∑ a ∈ P.support,
    ∑ b ∈ (P.coeff a).support, ‖τ (c * (P.coeff a).coeff b)‖
  let a₀ := 1 + ∑ τ : L →ₐ[ℚ] ℂ, ‖τ c‖
  let a₁ := 1 + ∑ τ : L →ₐ[ℚ] ℂ, e τ
  let n := Module.finrank ℚ L
  have enon (τ) : 0 ≤ e τ := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have apos : 0 < a₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have bpos : 0 < a₁ := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun τ _ => enon τ)
  have control₀ (τ : L →ₐ[ℚ] ℂ) : ‖τ c‖ ≤ a₀ :=
    (Finset.single_le_sum (f := fun τ : L →ₐ[ℚ] ℂ => ‖τ c‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ _)).trans (by dsimp [a₀]; linarith)
  have control₁ (τ : L →ₐ[ℚ] ℂ) : e τ ≤ a₁ :=
    (Finset.single_le_sum (f := e) (fun τ _ => enon τ) (Finset.mem_univ _)).trans (by dsimp [a₁]; linarith)
  refine ⟨a₀ * a₁^(n-1), mul_pos apos (pow_pos bpos _), ?_⟩
  intro x y D E hd he dInt eInt dx ey A B Ap Bp boundsD boundsE hz σ
  let value := eval₂ (eval y) x P
  let clear := D^m * (E^H * c)
  let scale := A^m * B^H
  have pos : 0 < scale := mul_pos (pow_pos Ap _) (pow_pos Bp _)
  have nz : clear ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) (mul_ne_zero (pow_ne_zero _ he) hc)
  have expanded : clear * value = D^m * (E^H * (c * eval₂ (eval y) x P)) := by
    simp only [clear, value, mul_assoc]
  have integral : IsIntegral ℤ (clear * value) := by
    rw [expanded]
    exact rayClearedBidegree_integral P x y D E c m H matrix orbit dInt eInt dx ey coeff
  have clearedBound (τ : L →ₐ[ℚ] ℂ) : ‖τ (clear * value)‖ ≤ a₁ * scale := by
    rw [expanded]
    exact (rayClearedBidegree_norm P x y D E c m H matrix orbit τ.toRingHom Ap.le Bp.le
      (boundsD τ).1 (boundsE τ).1 (boundsD τ).2 (boundsE τ).2).trans
      (mul_le_mul_of_nonneg_right (control₁ τ) pos.le)
  have constBound : ‖σ clear‖ ≤ a₀ * scale := by
    change ‖σ (D^m * (E^H * c))‖ ≤ _
    rw [map_mul, map_mul, map_pow, map_pow, norm_mul, norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ A^m * (B^H * a₀) :=
        mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) (boundsD σ).1 _)
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (boundsE σ).1 _)
            (control₀ σ) (norm_nonneg _) (pow_nonneg Bp.le _))
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (pow_nonneg Ap.le _)
      _ = _ := by dsimp [scale]; ac_rfl
  have lower := rayClearedValueNorm_lower value clear σ hz nz integral (mul_pos bpos pos)
    (mul_pos apos pos) clearedBound constBound
  have hn : 0 < n := Module.finrank_pos
  have combine : (a₀*scale) * (a₁*scale)^(n-1) = (a₀*a₁^(n-1))*scale^n := by
    rw [mul_pow, show n = 1 + (n-1) by omega, pow_add, pow_one]
    rw [show 1 + (n-1) - 1 = n-1 by omega]
    ac_rfl
  change 1 / ((a₀*scale) * (a₁*scale)^(n-1)) ≤ ‖σ value‖ at lower
  rwa [combine] at lower

end ArticleI.Manuscript
