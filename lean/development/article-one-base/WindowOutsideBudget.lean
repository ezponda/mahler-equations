import WindowBlockHeights
import BandStatements

/-! Outside-prime mass for the labelled arithmetic equality of §5. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

theorem smoothIndexPrimeFactors (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ) :
    (index S a).primeFactors ⊆ S := by
  intro p hp
  by_contra outside
  have zero : (index S a).factorization p = 0 := by
    unfold index
    rw [Nat.factorization_prod_apply (fun (q : S) _ => pow_ne_zero _ (hs q q.property).ne_zero)]
    simp [Nat.factorization_pow,fun q : S => (hs q q.property).factorization,
      Finsupp.single_eq_of_ne,show ∀ q : S, p ≠ q.val from fun q eq => outside (eq.symm ▸ q.property)]
  have nonzero : (index S a).factorization p ≠ 0 := by
    apply Finsupp.mem_support_iff.mp
    simpa only [Nat.support_factorization] using hp
  exact nonzero zero

/-- Smooth factors contribute no cost to the outside-prime product. -/
theorem windowOutsideMassMultiply (S : Alphabet) {u v : ℕ} (up : 0 < u) (vp : 0 < v)
    (smooth : v.primeFactors ⊆ S) :
    outsideBandMass S (u*v) = outsideBandMass S u := by
  unfold outsideBandMass
  rw [Nat.primeFactors_mul up.ne' vp.ne',filter_union]
  have no : (v.primeFactors.filter (fun p => p ∉ S)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (mem_filter.mp hp).2 (smooth (mem_filter.mp hp).1)
  rw [no,union_empty]
  apply prod_congr rfl
  intro p hp
  have zero : v.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa only [Nat.support_factorization] using
      (fun he => (mem_filter.mp hp).2 (smooth he) : p ∉ v.primeFactors)
  rw [Nat.factorization_mul up.ne' vp.ne',Finsupp.add_apply,zero,add_zero]

theorem windowOutsideMassLe (S : Alphabet) {m : ℕ} (mp : 0 < m) :
    outsideBandMass S m ≤ m := by
  conv_rhs => rw [← outsideBandMassFactor S mp.ne']
  apply Nat.le_mul_of_pos_right
  exact prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _)

/-- The labels distinguish targets, shifts, occurrences and an optional
offset. This bound gives the correct product for any sub-block, so
repeated numerical terms or empty label sets do not change the estimate. -/
theorem windowLabelledOutsideMass {I : Type} (S : Alphabet)
    (y : I → ℤ) (mult smooth : I → ℕ) (T : Finset I)
    (read : ∀ i ∈ T, (y i).natAbs = mult i*smooth i)
    (positive : ∀ i ∈ T, 0 < mult i ∧ 0 < smooth i)
    (smoothSupport : ∀ i ∈ T, (smooth i).primeFactors ⊆ S) :
    ∏ i ∈ T, outsideBandMass S (y i).natAbs ≤ ∏ i ∈ T, mult i := by
  apply Finset.prod_le_prod
  intro i hi
  rw [read i hi,windowOutsideMassMultiply S (positive i hi).1 (positive i hi).2 (smoothSupport i hi)]
  exact windowOutsideMassLe S (positive i hi).1

/-- Fixed cardinality groups and a strict exponent margin absorb all
constant factors on one common tail. -/
theorem windowOutsideBudget {I J : Type} [Fintype J] (S : Alphabet)
    (M : J → ℕ) (γ : J → ℝ) (C : J → ℝ) (cpos : ∀ j, 1 ≤ C j)
    (γpos : ∀ j, 0 ≤ γ j) (τ : ℝ) (gap : ∑ j, (M j : ℝ)*γ j < τ) :
    ∀ᶠ L : ℝ in atTop, ∀ (T : Finset I) (y : I → ℤ) (mult smooth : I → ℕ) (group : I → J),
      (∀ i ∈ T, (y i).natAbs = mult i*smooth i) →
      (∀ i ∈ T, 0 < mult i ∧ 0 < smooth i) →
      (∀ i ∈ T, (smooth i).primeFactors ⊆ S) →
      (∀ i ∈ T, (mult i : ℝ) ≤ C (group i)*L^(γ (group i))) →
      (∀ j, (T.filter (fun i => group i = j)).card ≤ M j) →
      ((∏ i ∈ T, outsideBandMass S (y i).natAbs : ℕ) : ℝ) ≤ L^τ := by
  let E := ∑ j : J, (M j : ℝ)*γ j
  let A := ∏ j : J, (C j)^(M j)
  have excess : 0 < τ-E := sub_pos.mpr gap
  have grow := (tendsto_rpow_atTop excess).eventually_ge_atTop A
  filter_upwards [grow,eventually_gt_atTop (1:ℝ)] with L fee large
  intro T y mult smooth group read positive support cap count
  have Lp : 0 < L := zero_lt_one.trans large
  have prefactor (j : J) : 1 ≤ C j*L^(γ j) :=
    one_le_mul_of_one_le_of_one_le (cpos j) (Real.one_le_rpow large.le (γpos j))
  have decomposition : ∏ i ∈ T, (mult i : ℝ) =
      ∏ j : J, ∏ i ∈ T.filter (fun i => group i = j), (mult i : ℝ) := by
    rw [prod_fiberwise_of_maps_to (fun i _ => mem_univ (group i))]
  have main (j : J) :
      ∏ i ∈ T.filter (fun i => group i = j), (mult i : ℝ) ≤
        C j^(M j)*L^((M j : ℝ)*γ j) := by
    calc
      _ ≤ ∏ _i ∈ T.filter (fun i => group i = j), C j * L^(γ j) := by
        apply prod_le_prod₀ (fun _ _ => by positivity)
        intro i hi
        simpa only [(mem_filter.mp hi).2] using cap i (mem_filter.mp hi).1
      _ ≤ (C j*L^(γ j))^(M j) := by
        rw [prod_const]
        exact pow_le_pow_right₀ (prefactor j) (count j)
      _ = _ := by
        rw [mul_pow,← Real.rpow_natCast (L ^ γ j),← Real.rpow_mul Lp.le,mul_comm (γ j)]
  calc
    _ ≤ (∏ i ∈ T, (mult i : ℝ)) := by
      exact_mod_cast windowLabelledOutsideMass S y mult smooth T read positive support
    _ ≤ A*L^E := by
      change (∏ i ∈ T, (mult i : ℝ)) ≤ (∏ j : J, C j^(M j))*L^(∑ j : J, (M j : ℝ)*γ j)
      rw [decomposition,Real.rpow_sum_of_pos Lp,← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => main j)
    _ ≤ L^(τ-E)*L^E := mul_le_mul_of_nonneg_right fee (Real.rpow_nonneg Lp.le _)
    _ = _ := by rw [← Real.rpow_add Lp,sub_add_cancel]

end ArticleI.Manuscript
