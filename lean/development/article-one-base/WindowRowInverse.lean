import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import BandStatements

/-! Polynomial cost of inverting the rational coefficient-row matrices. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem windowRationalDetBound (A : Matrix I I ℚ) (H : ℚ)
    (bound : ∀ i j, |A i j| ≤ H) :
    |A.det| ≤ (Fintype.card (Equiv.Perm I) : ℚ)*H^(Fintype.card I) := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm I, H^(Fintype.card I) := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul]
      have h : |(Equiv.Perm.sign σ : ℚ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq|eq <;> simp [eq]
      rw [h,one_mul,Finset.abs_prod]
      simpa only [prod_const,card_univ] using
        prod_le_prod₀ (s:=univ) (fun i _ => abs_nonneg (A (σ i) i)) (fun i _ => bound (σ i) i)
    _ = _ := by simp [nsmul_eq_mul]

/-- A common rational denominator of fixed-size coefficient rows
supplies a lower bound for the determinant. With entry bound `H ≥ 1`,
the inverse entry is bounded by the permutation count times
`(d*H)^card I`. This form includes the empty row family. -/
theorem windowRationalInverseBound (A : Matrix I I ℚ) (H : ℚ) (hH : 1 ≤ H)
    (d : ℕ) (dp : 0 < d) (B : Matrix I I ℤ)
    (entries : ∀ i j, |A i j| ≤ H) (clear : ∀ i j, (d:ℚ)*A i j = B i j)
    (nz : A.det ≠ 0) :
    ∀ i j, |(A⁻¹) i j| ≤ (Fintype.card (Equiv.Perm I) : ℚ)*((d:ℚ)*H)^(Fintype.card I) := by
  have pos : 0 < (d:ℚ) := by exact_mod_cast dp
  have he : (d:ℚ) • A = B.map (Int.castRingHom ℚ) := by
    ext i j
    exact clear i j
  have eqdet : (d:ℚ)^(Fintype.card I)*A.det = B.det := by
    rw [← Matrix.det_smul,he]
    exact (RingHom.map_det (Int.castRingHom ℚ) B).symm
  have Bnz : B.det ≠ 0 := by
    intro z
    rw [z,Int.cast_zero] at eqdet
    exact (mul_ne_zero (pow_ne_zero _ pos.ne') nz) eqdet
  have lower : (1:ℚ) ≤ (d:ℚ)^(Fintype.card I)*|A.det| := by
    rw [← abs_of_nonneg (pow_nonneg pos.le _),← abs_mul,eqdet]
    exact_mod_cast Int.one_le_abs Bnz
  have inverse : |A.det|⁻¹ ≤ (d:ℚ)^(Fintype.card I) := by
    apply (inv_le_iff_one_le_mul₀ (abs_pos.mpr nz)).mpr
    exact lower
  intro i j
  have unit := isUnit_iff_ne_zero.mpr nz
  rw [Matrix.nonsing_inv_apply A unit]
  change |((↑unit.unit⁻¹ : ℚ) * A.adjugate i j)| ≤ _
  rw [show (↑unit.unit⁻¹ : ℚ) = A.det⁻¹ by simp,abs_mul,abs_inv,Matrix.adjugate_apply]
  have updated (s t : I) : |(A.updateRow j (Pi.single i 1)) s t| ≤ H := by
    by_cases hj : s = j
    · subst s
      by_cases hi : t = i
      · simp [Matrix.updateRow_self,hi,hH]
      · simp [Matrix.updateRow_self,Pi.single_eq_of_ne hi,hH.trans' zero_le_one]
    · simpa [Matrix.updateRow_ne hj] using entries s t
  have adj := windowRationalDetBound (A.updateRow j (Pi.single i 1)) H updated
  calc
    _ ≤ (d:ℚ)^(Fintype.card I) * ((Fintype.card (Equiv.Perm I) : ℚ)*H^(Fintype.card I)) :=
      mul_le_mul inverse adj (abs_nonneg _) (pow_nonneg pos.le _)
    _ = _ := by rw [mul_pow]; ring
end ArticleI.Manuscript
