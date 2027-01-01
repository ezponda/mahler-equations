import MinimalSumHeight
import Exact.Targets
import Mathlib.NumberTheory.Padics.PadicNorm

/-! The exact local product for the primitive integer tuples in A.2. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

private theorem padicNorm_int_factorization {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    (padicNorm p (z : ℚ) : ℝ) = ((p : ℝ)^z.natAbs.factorization p)⁻¹ := by
  have hq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int, padicValInt,
    Nat.factorization_def _ hp, zpow_neg, zpow_natCast]
  push_cast
  rfl

/-- At the places in the specified alphabet, the archimedean norm times
the nonarchimedean norms equals the integer part of the coordinate
supported outside that alphabet. -/
theorem coordinateOutsideMass (S : Alphabet) (hs : PrimeSet S) {z : ℤ} (hz : z ≠ 0) :
    (z.natAbs : ℝ) * (∏ p : S, (padicNorm p.val (z : ℚ) : ℝ)) =
      (outsideBandMass S z.natAbs : ℝ) := by
  have inside :
      (∏ p ∈ z.natAbs.primeFactors with p ∈ S, p^z.natAbs.factorization p) =
        ∏ p ∈ S, p^z.natAbs.factorization p := by
    apply prod_subset (fun p hp => (mem_filter.mp hp).2)
    intro p hp hnot
    have nf : p ∉ z.natAbs.primeFactors := fun h => hnot (mem_filter.mpr ⟨h,hp⟩)
    have zero : z.natAbs.factorization p = 0 := Finsupp.notMem_support_iff.mp nf
    rw [zero, pow_zero]
  have fact := outsideBandMassFactor S (Int.natAbs_ne_zero.mpr hz)
  rw [inside] at fact
  have factor : (outsideBandMass S z.natAbs : ℝ) *
      (∏ p ∈ S, (p:ℝ)^z.natAbs.factorization p) = (z.natAbs : ℝ) := by
    exact_mod_cast fact
  have each (p : S) :
      (padicNorm p.val (z : ℚ) : ℝ) = ((p.val:ℝ)^z.natAbs.factorization p.val)⁻¹ :=
    padicNorm_int_factorization (hs _ p.property) hz
  simp_rw [each]
  rw [prod_inv_distrib]
  rw [← prod_coe_sort S (fun p => (p:ℝ)^z.natAbs.factorization p)] at factor
  rw [← factor, mul_assoc, mul_inv_cancel₀, mul_one]
  exact (prod_pos (fun p _ => pow_pos (by exact_mod_cast (hs _ p.property).pos) _)).ne'

/-- The selected finite-place coordinate can have norm one even when
other entries are divisible by the prime. The choice may depend on the
place and on the tuple. -/
theorem primitiveCoordinateUnit {I : Type} (z : I → ℤ)
    (primitive : ∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1)
    {p : ℕ} (hp : p.Prime) :
    ∃ i, padicNorm p (z i : ℚ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! h
  apply hp.ne_one
  apply primitive p
  intro i
  have divides : (p : ℤ) ∣ z i :=
    not_not.mp (mt (padicNorm.int_eq_one_iff (z i)).mpr (h i))
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr divides)

/-- The forms at infinity omit a coordinate of maximal absolute value.
At each finite place they omit a unit coordinate. -/
noncomputable def omittedLocalProduct {n : ℕ} (S : Alphabet) (z : Fin (n+1) → ℤ)
    (a : Fin (n+1)) (b : S → Fin (n+1)) : ℝ :=
  (∏ j : Fin n, ((z (a.succAbove j)).natAbs : ℝ)) *
    (∏ p : S, ∏ j : Fin n, (padicNorm p.val (z ((b p).succAbove j) : ℚ) : ℝ))

/-- The local product has precisely one archimedean height in its
denominator. All the omitted finite-place factors equal one. -/
theorem outsideMass_eq_height_mul_omitted {n : ℕ} (S : Alphabet) (hs : PrimeSet S)
    (z : Fin (n+1) → ℤ) (nz : ∀ i, z i ≠ 0)
    (a : Fin (n+1)) (b : S → Fin (n+1))
    (maximal : (z a).natAbs = minimalTupleHeight z)
    (unit : ∀ p : S, padicNorm p.val (z (b p) : ℚ) = 1) :
    ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) =
      (minimalTupleHeight z : ℝ) * omittedLocalProduct S z a b := by
  push_cast
  simp_rw [← coordinateOutsideMass S hs (nz _)]
  rw [prod_mul_distrib, prod_comm (s := (univ : Finset (Fin (n+1)))) (t := (univ : Finset S))]
  rw [Fin.prod_univ_succAbove (fun i => ((z i).natAbs : ℝ)) a, maximal]
  have drop (p : S) :
      (∏ i : Fin (n+1), (padicNorm p.val (z i : ℚ) : ℝ)) =
        ∏ j : Fin n, (padicNorm p.val (z ((b p).succAbove j) : ℚ) : ℝ) := by
    rw [Fin.prod_univ_succAbove _ (b p), unit p, Rat.cast_one, one_mul]
  simp_rw [drop]
  rw [omittedLocalProduct, mul_assoc]

/-- Every primitive tuple meeting the manuscript's outside-mass bound
gives a strict local-product inequality. The fixed slack is chosen
before the tuple and only uses its prescribed exponent. -/
theorem primitiveLocalProduct {n : ℕ} (S : Alphabet) (hs : PrimeSet S)
    (θ : ℝ) (θlt : θ < 1) (z : Fin (n+1) → ℤ) (nz : ∀ i, z i ≠ 0)
    (primitive : ∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1)
    (large : 1 < minimalTupleHeight z)
    (mass : ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) ≤
      (minimalTupleHeight z : ℝ)^θ) :
    ∃ (a : Fin (n+1)) (b : S → Fin (n+1)),
      omittedLocalProduct S z a b < (minimalTupleHeight z : ℝ)^(-(1-θ)/2 : ℝ) := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup univ univ_nonempty (fun i => (z i).natAbs)
  choose b hb using fun p : S => primitiveCoordinateUnit z primitive (hs p.val p.property)
  refine ⟨a,b,?_⟩
  have Hlarge : (1:ℝ) < minimalTupleHeight z := by exact_mod_cast large
  let H := (minimalTupleHeight z : ℝ)
  have Hp : 0 < H := zero_lt_one.trans Hlarge
  rw [outsideMass_eq_height_mul_omitted S hs z nz a b ha.symm hb] at mass
  have small : omittedLocalProduct S z a b ≤ H^(θ-1 : ℝ) := by
    rw [Real.rpow_sub Hp,Real.rpow_one]
    exact (le_div_iff₀ Hp).mpr (by simpa only [mul_comm] using mass)
  exact small.trans_lt (Real.rpow_lt_rpow_of_exponent_lt Hlarge (by linarith))

end ArticleI.Manuscript
