import RayRecurrentIdeal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The rational span of recurrent displacements in the synchronized
scalar orbit. The argument uses a uniform error bound before the
requested return spacing. -/
namespace ArticleI.Manuscript
open scoped BigOperators

set_option autoImplicit false

def rayReturnSet {I : Type} (k : ℕ → I → ℕ) (Z : Set ℕ) (d : I → ℕ) (D : ℕ) :=
  {t ∈ Z | ∃ u ∈ Z, t ≤ u+D ∧ u ≤ t+D ∧ ∀ i, k u i = k t i + d i}

def rayReturnDirections {I : Type} (k : ℕ → I → ℕ) (Z : Set ℕ) : Set (I → ℕ) :=
  {d | ∃ D : ℕ, RayPiecewiseSyndetic (rayReturnSet k Z d D)}

private theorem rayPiecewiseSyndetic_nonempty {Z : Set ℕ} (h : RayPiecewiseSyndetic Z) :
    Z.Nonempty := by
  obtain ⟨B, long⟩ := h
  obtain ⟨a, span⟩ := long 0
  obtain ⟨t, ht, _, _⟩ := span a le_rfl (by simp)
  exact ⟨t, ht⟩

private theorem castDirection_gap {I : Type} (θ : I → ℝ)
    (k : ℕ → I → ℕ) (E : ℕ) (error : ∀ t i, |(k t i : ℝ) - t * θ i| ≤ E)
    (t u : ℕ) (d : I → ℕ) (diff : ∀ i, k u i = k t i + d i) (i : I) :
    |(d i : ℝ) - ((u : ℝ) - t) * θ i| ≤ 2 * (E : ℝ) := by
  have cast : (k u i : ℝ) = (k t i : ℝ) + (d i : ℝ) := by exact_mod_cast diff i
  have errEq : (d i : ℝ) - ((u : ℝ) - t) * θ i =
      ((k u i : ℝ) - (u : ℝ) * θ i) - ((k t i : ℝ) - (t : ℝ) * θ i) := by linarith
  rw [errEq]
  exact (abs_sub _ _).trans (by linarith [error u i, error t i])

/-- Annihilating all recurring depth displacements forces a rational
linear functional to annihilate the real vector of growth rates. -/
theorem rayReturnDirections_annihilateRate {I : Type} [Fintype I] (θ : I → ℝ)
    (positive : ∀ i, 0 < θ i) (k : ℕ → I → ℕ) (E : ℕ)
    (mono : ∀ i, Monotone fun t => k t i)
    (error : ∀ t i, |(k t i : ℝ) - t * θ i| ≤ E)
    {Z : Set ℕ} (large : RayPiecewiseSyndetic Z) (a : I → ℚ)
    (annihilates : ∀ d ∈ rayReturnDirections k Z, (∑ i, a i * (d i : ℚ)) = 0) :
    (∑ i, (a i : ℝ) * θ i) = 0 := by
  let c : ℝ := ∑ i, (a i : ℝ) * θ i
  let cap : ℝ := ∑ i, |(a i : ℝ)| * (2 * (E : ℝ))
  by_contra nonzero
  have cpos : 0 < |c| := abs_pos.mpr nonzero
  obtain ⟨e, big⟩ := exists_nat_gt (cap / |c|)
  obtain ⟨B, recur⟩ := raySchedule_recurrentDisplacement θ positive k E mono error large
  obtain ⟨d, frequent⟩ := recur e
  have hd : d ∈ rayReturnDirections k Z := ⟨e+B, frequent.mono (by
    rintro t ⟨ht, u, hu, lo, hi, diff⟩
    exact ⟨ht, u, hu, by omega, by omega, diff⟩)⟩
  obtain ⟨t, _, u, _, tu, _, diff⟩ := rayPiecewiseSyndetic_nonempty frequent
  have ann : (∑ i, (a i : ℝ) * (d i : ℝ)) = 0 := by exact_mod_cast annihilates d hd
  have bound : |∑ i, (a i : ℝ) * ((d i : ℝ) - ((u : ℝ) - t) * θ i)| ≤ cap := calc
    _ ≤ ∑ i, |(a i : ℝ) * ((d i : ℝ) - ((u : ℝ) - t) * θ i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ cap := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (castDirection_gap θ k E error t u d diff i) (abs_nonneg _)
  have read : (∑ i, (a i : ℝ) * ((d i : ℝ) - ((u : ℝ) - t) * θ i)) =
      -(((u : ℝ) - t) * c) := by
    rw [show (∑ i, (a i : ℝ) * ((d i : ℝ) - ((u : ℝ) - t) * θ i)) =
        ∑ i, ((a i : ℝ) * (d i : ℝ) - ((u : ℝ) - t) * ((a i : ℝ) * θ i)) from
      Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_sub_distrib, ann, ← Finset.mul_sum, zero_sub]
  have te : (e : ℝ) ≤ (u : ℝ) - t := by
    have rr : (t : ℝ) + e ≤ u := by exact_mod_cast tu
    linarith
  rw [read, abs_neg, abs_mul, abs_of_nonneg ((Nat.cast_nonneg e).trans te)] at bound
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right te cpos.le).trans bound))
    ((div_lt_iff₀ cpos).mp big)

/-- Every lattice schedule vector belongs to the rational span of the
actual return directions. The integer lattice conclusion can thus
be obtained by clearing denominators once in a fixed basis. -/
theorem raySchedule_in_returnSpan {I : Type} [Fintype I] (θ : I → ℝ)
    (positive : ∀ i, 0 < θ i) (k : ℕ → I → ℕ) (E : ℕ)
    (mono : ∀ i, Monotone fun t => k t i)
    (error : ∀ t i, |(k t i : ℝ) - t * θ i| ≤ E)
    (lattice : ∀ a : I → ℚ, (∑ i, (a i : ℝ) * θ i) = 0 →
      ∀ t, (∑ i, a i * (k t i : ℚ)) = 0)
    {Z : Set ℕ} (large : RayPiecewiseSyndetic Z) (t : ℕ) :
    let cast (d : I → ℕ) : I → ℚ := fun i => d i
    cast (k t) ∈ Submodule.span ℚ (cast '' rayReturnDirections k Z) := by
  classical
  let cast (d : I → ℕ) : I → ℚ := fun i => d i
  let L : Submodule ℚ (I → ℚ) := Submodule.span ℚ (cast '' rayReturnDirections k Z)
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L (cast (k t))).mp
  intro ℓ hℓ
  let a (i : I) := ℓ (Pi.single i (1 : ℚ))
  have read (x : I → ℚ) : ℓ x = ∑ i, a i * x i := by
    have sum : (∑ i, x i • Pi.single i (1 : ℚ)) = x := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ ne
        simp [Pi.single_eq_of_ne ne.symm]
      · simp
    calc
      ℓ x = ℓ (∑ i, x i • Pi.single i (1 : ℚ)) := congrArg ℓ sum.symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [a, mul_comm]
  rw [read]
  apply lattice a _ t
  apply rayReturnDirections_annihilateRate θ positive k E mono error large
  intro d hd
  rw [← read (cast d)]
  exact (Submodule.mem_dualAnnihilator ℓ).mp hℓ _ (Submodule.subset_span ⟨d, hd, rfl⟩)

end ArticleI.Manuscript
