import Mathlib

/-!
# The determinant estimates of Lemma `thintiming`

Lemma `thintiming` (Nested scales) of Article I-R9 gives the scales of the
proof of Theorem `thin` without the subspace theorem. For `m ≥ 2` its proof
compares, for two subintervals of times with a common span `V` of the bad rows,
the coefficient `λ_i` of the form `Σ(x) = Σ_i x_i` restricted to `V`, in a set
`I` of coordinates on which the projection of `V` is injective:

> For `ϱ` independent rows from one child, Cramer's rule expresses `λ_i` as a
> quotient of two determinants: in the numerator the column `i` is replaced by
> the values of `Σ`. The unreplaced columns of a determinant formed from a child
> with left end `a'` are divisible by the `D_{i'}(⌈a'⌉)`, since the divisors are
> nested.

This file proves these two estimates for an `r × r` integer matrix `N` of
independent rows (rows = bad rows, columns = chosen coordinates), column
divisors `d_l`, column bounds `c_l` and a bound `c₀` for the sums:

* `coeff_lower`: if `λ_j ≠ 0`, then `∏_{l ≠ j} |d_l| ≤ r! (∏_l c_l) |λ_j|`;
* `coeff_upper`: `(∏_l |d_l|) |λ_j| ≤ r! c₀ ∏_{l ≠ j} c_l`.

The tree of intervals and the rank count of the proof are not formalized here.
-/

set_option autoImplicit false

namespace CandidateI.Timing

open Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If every entry of column `j` is divisible by `d j`, then `∏ d j ∣ det M`. -/
theorem prod_dvd_det (M : Matrix n n ℤ) (d : n → ℤ) (h : ∀ i j, d j ∣ M i j) :
    (∏ j, d j) ∣ M.det := by
  choose M' hM' using h
  have e : M = Matrix.of M' * diagonal d := by
    ext i j
    rw [mul_diagonal, of_apply, hM' i j, mul_comm]
  rw [e, det_mul, det_diagonal]
  exact Dvd.intro_left _ rfl

/-- With columns divisible by `d j` and `det M ≠ 0`, `|∏ d j| ≤ |det M|`. -/
theorem abs_prod_le_abs_det (M : Matrix n n ℤ) (d : n → ℤ) (h : ∀ i j, d j ∣ M i j)
    (hM : M.det ≠ 0) : |∏ j, d j| ≤ |M.det| :=
  Int.le_of_dvd (abs_pos.mpr hM) ((abs_dvd_abs _ _).mpr (prod_dvd_det M d h))

/-- Leibniz bound with one bound per column: `|det M| ≤ r! ∏_j c_j`. -/
theorem abs_det_le (M : Matrix n n ℝ) (c : n → ℝ) (h : ∀ i j, |M i j| ≤ c j) :
    |M.det| ≤ (Fintype.card n).factorial * ∏ j, c j := by
  rw [det_apply']
  have hsign (σ : Equiv.Perm n) :
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i| = ∏ i, |M (σ i) i| := by
    rw [abs_mul, abs_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s <;> simp [s]
  calc |∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm n, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm n, ∏ i, |M (σ i) i| := by
        refine sum_congr rfl fun σ _ => ?_
        exact hsign σ
    _ ≤ ∑ _σ : Equiv.Perm n, ∏ j, c j :=
        sum_le_sum fun σ _ => Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => h _ _)
    _ = (Fintype.card n).factorial * ∏ j, c j := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- Cramer's rule in the form used: `det N · λ_j = det (N with column j
replaced by s)` when `N λ = s`. -/
theorem cramer_coeff {R : Type*} [CommRing R] (N : Matrix n n R) (s v : n → R)
    (h : N *ᵥ v = s) (j : n) : N.det * v j = (N.updateCol j s).det := by
  have e := congrArg (fun w => N.adjugate *ᵥ w) h
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at e
  rw [← cramer_eq_adjugate_mulVec] at e
  have := congrFun e j
  rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at this
  exact this

omit [Fintype n] in
/-- The integer matrix `N` with column `j` replaced by `s`, read in `ℝ`. -/
theorem map_updateCol (N : Matrix n n ℤ) (s : n → ℤ) (j : n) :
    ((N.updateCol j s).map (Int.cast : ℤ → ℝ)) =
      (N.map (Int.cast : ℤ → ℝ)).updateCol j fun i => (s i : ℝ) := by
  ext i l
  by_cases hl : l = j
  · subst hl
    simp
  · simp [hl]

theorem cast_det (N : Matrix n n ℤ) : ((N.det : ℤ) : ℝ) = (N.map (Int.cast : ℤ → ℝ)).det :=
  (Int.castRingHom ℝ).map_det N

/-- **Lower bound for a nonzero coefficient** (left child in the proof of
Lemma `thintiming`). -/
theorem coeff_lower (N : Matrix n n ℤ) (s : n → ℤ) (d : n → ℤ) (c : n → ℝ)
    (hd : ∀ i l, d l ∣ N i l) (hc : ∀ i l, |(N i l : ℝ)| ≤ c l) (hN : N.det ≠ 0)
    (v : n → ℝ) (hv : N.map (Int.cast : ℤ → ℝ) *ᵥ v = fun i => (s i : ℝ)) (j : n)
    (hj : v j ≠ 0) :
    |((∏ l ∈ univ.erase j, d l : ℤ) : ℝ)| ≤ (Fintype.card n).factorial * (∏ l, c l) * |v j| := by
  have e := cramer_coeff _ _ v hv j
  rw [← map_updateCol, ← cast_det, ← cast_det] at e
  have num0 : (N.updateCol j s).det ≠ 0 := by
    intro z
    rw [z, Int.cast_zero] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hN) hj e
  have dvd : (∏ l ∈ univ.erase j, d l) ∣ (N.updateCol j s).det := by
    have h := prod_dvd_det (N.updateCol j s) (Function.update d j 1) (by
      intro i l
      by_cases hl : l = j
      · subst hl
        simp
      · simp only [updateCol_apply, hl, ite_false, Function.update_of_ne hl]
        exact hd i l)
    rwa [prod_update_of_mem (mem_univ j), one_mul, sdiff_singleton_eq_erase] at h
  have low : |(∏ l ∈ univ.erase j, d l)| ≤ |(N.updateCol j s).det| :=
    Int.le_of_dvd (abs_pos.mpr num0) ((abs_dvd_abs _ _).mpr dvd)
  have low' : |((∏ l ∈ univ.erase j, d l : ℤ) : ℝ)| ≤ |(((N.updateCol j s).det : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast low
  have up : |(N.map (Int.cast : ℤ → ℝ)).det| ≤ (Fintype.card n).factorial * ∏ l, c l :=
    abs_det_le _ c fun i l => by simpa using hc i l
  rw [← e, abs_mul, cast_det] at low'
  calc |((∏ l ∈ univ.erase j, d l : ℤ) : ℝ)|
      ≤ |(N.map (Int.cast : ℤ → ℝ)).det| * |v j| := low'
    _ ≤ (Fintype.card n).factorial * (∏ l, c l) * |v j| :=
        mul_le_mul_of_nonneg_right up (abs_nonneg _)

/-- **Upper bound for a coefficient** (right child in the proof of Lemma
`thintiming`). -/
theorem coeff_upper (N : Matrix n n ℤ) (s : n → ℤ) (d : n → ℤ) (c : n → ℝ) (c₀ : ℝ)
    (hd : ∀ i l, d l ∣ N i l) (hc : ∀ i l, |(N i l : ℝ)| ≤ c l)
    (hs : ∀ i, |(s i : ℝ)| ≤ c₀) (hN : N.det ≠ 0)
    (v : n → ℝ) (hv : N.map (Int.cast : ℤ → ℝ) *ᵥ v = fun i => (s i : ℝ)) (j : n) :
    |((∏ l, d l : ℤ) : ℝ)| * |v j| ≤ (Fintype.card n).factorial * (c₀ * ∏ l ∈ univ.erase j, c l) := by
  have e := cramer_coeff _ _ v hv j
  have low : |((∏ l, d l : ℤ) : ℝ)| ≤ |(N.map (Int.cast : ℤ → ℝ)).det| := by
    rw [← cast_det, ← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast abs_prod_le_abs_det N d hd hN
  have up : |((N.map (Int.cast : ℤ → ℝ)).updateCol j fun i => (s i : ℝ)).det| ≤
      (Fintype.card n).factorial * ∏ l, Function.update c j c₀ l := by
    refine abs_det_le _ _ fun i l => ?_
    by_cases hl : l = j
    · subst hl
      simpa using hs i
    · simpa [updateCol_apply, hl, Function.update_of_ne hl] using hc i l
  rw [prod_update_of_mem (mem_univ j), sdiff_singleton_eq_erase] at up
  calc |((∏ l, d l : ℤ) : ℝ)| * |v j| ≤ |(N.map (Int.cast : ℤ → ℝ)).det| * |v j| :=
        mul_le_mul_of_nonneg_right low (abs_nonneg _)
    _ = |((N.map (Int.cast : ℤ → ℝ)).updateCol j fun i => (s i : ℝ)).det| := by
        rw [← abs_mul, e]
    _ ≤ (Fintype.card n).factorial * (c₀ * ∏ l ∈ univ.erase j, c l) := up

end CandidateI.Timing
