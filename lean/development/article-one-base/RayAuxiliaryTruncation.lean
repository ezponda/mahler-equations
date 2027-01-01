import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! The auxiliary polynomial is built by multiplying the formal
series first, then truncating in the orbit variables alone. -/

namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The formal coefficient version of the row τYg in the
auxiliary construction. The monomial functions g are expanded
only in the orbit variables. -/
noncomputable def rayFormalAuxiliaryForm {K Z L : Type} [Field K] [Fintype L]
    (τ : L → K) (g : L → MvPowerSeries Z K) :
    MvPowerSeries Z (MvPolynomial (L × L) K) :=
  ∑ ij : L × L, MvPowerSeries.C (MvPolynomial.X ij) *
    MvPowerSeries.map MvPolynomial.C (MvPowerSeries.C (τ ij.1) * g ij.2)

theorem rayFormalAuxiliaryForm_coeff {K Z L : Type} [Field K] [Fintype L]
    (τ : L → K) (g : L → MvPowerSeries Z K) (a : Z →₀ ℕ) :
    MvPowerSeries.coeff a (rayFormalAuxiliaryForm τ g) =
      ∑ ij : L × L, MvPolynomial.X ij *
        MvPolynomial.C (τ ij.1 * MvPowerSeries.coeff a (g ij.2)) := by
  simp only [rayFormalAuxiliaryForm, map_sum, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_map]

theorem rayFormalAuxiliaryForm_degree {K Z L : Type} [Field K] [Fintype L]
    (τ : L → K) (g : L → MvPowerSeries Z K) (a : Z →₀ ℕ) :
    (MvPowerSeries.coeff a (rayFormalAuxiliaryForm τ g)).totalDegree ≤ 1 := by
  rw [rayFormalAuxiliaryForm_coeff]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro ij _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp only [MvPolynomial.totalDegree_X,
    MvPolynomial.totalDegree_C, add_zero, le_refl])


private theorem raySeriesCoeffDegree_mul {K Y Z : Type} [CommSemiring K]
    (P F : MvPowerSeries Z (MvPolynomial Y K)) (D E : ℕ)
    (hP : ∀ a, (MvPowerSeries.coeff a P).totalDegree ≤ D)
    (hF : ∀ a, (MvPowerSeries.coeff a F).totalDegree ≤ E)
    (a : Z →₀ ℕ) :
    (MvPowerSeries.coeff a (P * F)).totalDegree ≤ D + E := by
  classical
  rw [MvPowerSeries.coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro b _
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP b.1) (hF b.2))

private theorem raySeriesCoeffDegree_pow {K Y Z : Type} [CommSemiring K]
    (F : MvPowerSeries Z (MvPolynomial Y K)) (d : ℕ)
    (hF : ∀ a, (MvPowerSeries.coeff a F).totalDegree ≤ d) (j : ℕ) :
    ∀ a, (MvPowerSeries.coeff a (F ^ j)).totalDegree ≤ j * d := by
  classical
  induction j with
  | zero =>
    intro a
    by_cases ha : a = 0 <;> simp [MvPowerSeries.coeff_one, ha]
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact raySeriesCoeffDegree_mul _ _ _ _ ih hF

/-- This is the linear Taylor truncation of the sum of the actual
powers of a fixed formal series in the orbit variables. The matrix
polynomial coefficients are left intact. -/
noncomputable def rayAuxiliaryTruncate {A Z : Type} [CommRing A] [Fintype Z] [DecidableEq Z]
    {d : ℕ} (p : ℕ) (F : MvPowerSeries Z A) :
    (Fin (d + 1) → MvPowerSeries Z A) →ₗ[A] MvPolynomial Z A := by
  let sumMap : (Fin (d + 1) → MvPowerSeries Z A) →ₗ[A] MvPowerSeries Z A :=
    { toFun := fun P => ∑ j, P j * F ^ (j : ℕ)
      map_add' := fun P Q => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c P => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum] }
  exact (MvPowerSeries.truncTotal p).comp sumMap

/-- Multiplication by the first d powers of a linear matrix form
increases the matrix degree by at most d, while the actual orbit
truncation has degree strictly below its own cutoff. -/
theorem rayAuxiliaryTruncate_degree {K Y Z : Type} [CommRing K] [Fintype Z] [DecidableEq Z]
    {d : ℕ} (p D : ℕ) (hp : 0 < p) (F : MvPowerSeries Z (MvPolynomial Y K))
    (linear : ∀ a, (MvPowerSeries.coeff a F).totalDegree ≤ 1)
    (P : Fin (d + 1) → MvPowerSeries Z (MvPolynomial Y K))
    (degree : ∀ j a, (MvPowerSeries.coeff a (P j)).totalDegree ≤ D) :
    (rayAuxiliaryTruncate p F P).totalDegree < p ∧
      ∀ a, ((rayAuxiliaryTruncate p F P).coeff a).totalDegree ≤ D + d := by
  let G := ∑ j, P j * F ^ (j : ℕ)
  change (MvPowerSeries.truncTotal p G).totalDegree < p ∧
    ∀ a, ((MvPowerSeries.truncTotal p G).coeff a).totalDegree ≤ D + d
  refine ⟨MvPowerSeries.totalDegree_truncTotal_lt G hp.ne', ?_⟩
  intro a
  by_cases small : a.degree < p
  · rw [MvPowerSeries.coeff_truncTotal G small]
    simp only [G, map_sum]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    have bound := raySeriesCoeffDegree_mul (P j) (F ^ (j : ℕ)) D ((j : ℕ) * 1)
      (degree j) (raySeriesCoeffDegree_pow F 1 linear j) a
    exact bound.trans (Nat.add_le_add_left (by simpa using Nat.le_of_lt_succ j.isLt) _)
  · rw [MvPowerSeries.coeff_truncTotal_eq_zero G (Nat.le_of_not_gt small)]
    simp

/-- The subtracted polynomial is exactly the part of the untruncated
series below the cutoff. The coefficients in matrix variables are
unchanged by the truncation. -/
theorem rayAuxiliaryTruncate_remainder {K Y Z : Type} [CommRing K] [Fintype Z] [DecidableEq Z]
    {d : ℕ} (p : ℕ) (F : MvPowerSeries Z (MvPolynomial Y K))
    (P : Fin (d + 1) → MvPowerSeries Z (MvPolynomial Y K))
    (a : Z →₀ ℕ) (ha : a.degree < p) :
    MvPowerSeries.coeff a ((∑ j, P j * F ^ (j : ℕ)) - (rayAuxiliaryTruncate p F P : MvPowerSeries Z (MvPolynomial Y K))) = 0 := by
  let G := ∑ j, P j * F ^ (j : ℕ)
  change MvPowerSeries.coeff a (G - (MvPowerSeries.truncTotal p G : MvPowerSeries Z (MvPolynomial Y K))) = 0
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal G ha, sub_self]

/-- A strict dimension inequality supplies a nonzero tuple for the
actual Taylor truncation map modulo a subspace of relations. The
spaces and their membership are fixed before finding the tuple. -/
theorem rayAuxiliaryTruncate_exists_kernel {K Y Z Q : Type} [Field K] [Fintype Z] [DecidableEq Z]
    [AddCommGroup Q] [Module K Q] [Module.Finite K Q]
    {d : ℕ} (p : ℕ) (F : MvPowerSeries Z (MvPolynomial Y K))
    (S : Submodule K (Fin (d + 1) → MvPowerSeries Z (MvPolynomial Y K)))
    (T : Submodule K (MvPolynomial Z (MvPolynomial Y K))) (projection : T →ₗ[K] Q)
    (image : ∀ P ∈ S, rayAuxiliaryTruncate p F P ∈ T)
    (dimensions : Module.finrank K Q < Module.finrank K S) :
    ∃ P : S, P ≠ 0 ∧ projection ⟨rayAuxiliaryTruncate p F P.val, image P.val P.property⟩ = 0 := by
  let trunc := (rayAuxiliaryTruncate (d := d) p F).restrictScalars K
  let toSpace := (trunc.comp S.subtype).codRestrict T (fun P => image P.val P.property)
  let toQuot := projection.comp toSpace
  by_contra! no
  have ker : toQuot.ker = ⊥ := by
    apply bot_unique
    intro P hP
    have zero : P = 0 := by
      by_contra nz
      exact no P nz hP
    rw [zero]
    exact Submodule.zero_mem _
  exact dimensions.not_ge (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp ker))

end ArticleI.Manuscript
