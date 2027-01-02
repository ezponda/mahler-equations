import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-! The descending comparison of polar coefficients on a common fibre in the proof of Lemma 5.5. -/

namespace ArticleI.R2D1

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

private theorem constantCoeff_eval₂ (p : Polynomial K) (u : PowerSeries K) :
    PowerSeries.coeff 0 (p.eval₂ PowerSeries.C u) = p.eval (PowerSeries.constantCoeff u) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp

/-- After multiplication by a common local parameter to the highest pole order, the
coefficients below that order vanish at every point of the fibre. Each entire
polynomial multiplier then vanishes, so it contributes zero to all later orders. -/
theorem fiberPolarElimination (fiber : Finset K) (order : ℕ)
    (arc : K → PowerSeries K) (center : ∀ a ∈ fiber, PowerSeries.constantCoeff (arc a) = a)
    (A : ℕ → Polynomial K) (width : ∀ j < order, (A j).natDegree < fiber.card)
    (regular : ∀ a ∈ fiber, ∀ n < order,
      PowerSeries.coeff n (∑ j ∈ Finset.range order,
        PowerSeries.X ^ j * (A j).eval₂ PowerSeries.C (arc a)) = 0) :
    ∀ n < order, A n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ fiber ?_ (width n hn)
    intro a ha
    have read := regular a ha n hn
    rw [map_sum, Finset.sum_eq_single n] at read
    · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        constantCoeff_eval₂, center a ha] at read
      exact read
    · intro j hj ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · simp [ih j lt (lt.trans hn)]
      · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt gt)]
    · intro missing
      exact (missing (Finset.mem_range.mpr hn)).elim

/-- Form the multipliers from the same polar coefficients at every fibre point.
The bound is on the original relation coefficients, before any elimination. -/
theorem commonFiberCoefficients {ι : Type*} [Fintype ι] (fiber : Finset K) (order bound : ℕ)
    (arc : K → PowerSeries K) (center : ∀ a ∈ fiber, PowerSeries.constantCoeff (arc a) = a)
    (A : ι → Polynomial K) (polar : ℕ → ι → K)
    (degree : ∀ i, (A i).natDegree ≤ bound) (wide : bound < fiber.card)
    (regular : ∀ a ∈ fiber, ∀ n < order,
      PowerSeries.coeff n (∑ j ∈ Finset.range order, PowerSeries.X ^ j *
        (∑ i, Polynomial.C (polar j i) * A i).eval₂ PowerSeries.C (arc a)) = 0) :
    ∀ n < order, ∑ i, Polynomial.C (polar n i) * A i = 0 := by
  apply fiberPolarElimination fiber order arc center _ _ regular
  intro j _
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ ?_) wide
  intro i _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (degree i)

noncomputable def powerFiber (s : ℕ) (w : K) : Finset K := by
  classical
  exact (((Polynomial.X : Polynomial K) ^ s - Polynomial.C w).roots).toFinset

theorem mem_powerFiber {s : ℕ} (hs : 0 < s) {w a : K} :
    a ∈ powerFiber s w ↔ a ^ s = w := by
  classical
  simp [powerFiber, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hs w), sub_eq_zero]

theorem card_powerFiber [CharZero K] [IsAlgClosed K] {s : ℕ} (hs : 0 < s)
    {w : K} (hw : w ≠ 0) : (powerFiber s w).card = s := by
  classical
  let p := (Polynomial.X : Polynomial K) ^ s - Polynomial.C w
  have sep : p.Separable := Polynomial.separable_X_pow_sub_C w (Nat.cast_ne_zero.mpr hs.ne') hw
  have split : p.Splits := IsAlgClosed.splits p
  change p.roots.toFinset.card = s
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep), ← split.natDegree_eq_card_roots]
  exact Polynomial.natDegree_X_pow_sub_C

/-- Positive-slope comparison on the concrete fibre `a ^ s = w`. The
local expansions have a common series coordinate centered at each root. -/
theorem powerFiberCoefficients [CharZero K] [IsAlgClosed K] {ι : Type*} [Fintype ι]
    {s : ℕ} (hs : 0 < s) {w : K} (hw : w ≠ 0) (order bound : ℕ)
    (arc : K → PowerSeries K) (center : ∀ a, a ^ s = w → PowerSeries.constantCoeff (arc a) = a)
    (A : ι → Polynomial K) (polar : ℕ → ι → K)
    (degree : ∀ i, (A i).natDegree ≤ bound) (wide : bound < s)
    (regular : ∀ a, a ^ s = w → ∀ n < order,
      PowerSeries.coeff n (∑ j ∈ Finset.range order, PowerSeries.X ^ j *
        (∑ i, Polynomial.C (polar j i) * A i).eval₂ PowerSeries.C (arc a)) = 0) :
    ∀ n < order, ∑ i, Polynomial.C (polar n i) * A i = 0 := by
  refine commonFiberCoefficients (powerFiber s w) order bound arc
    (fun a ha => center a ((mem_powerFiber hs).mp ha)) A polar degree ?_ ?_
  · rwa [card_powerFiber hs hw]
  · intro a ha
    exact regular a ((mem_powerFiber hs).mp ha)

end ArticleI.R2D1
