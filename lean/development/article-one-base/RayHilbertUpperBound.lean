import RayHilbertNumerators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A rectangular Hilbert bound for all numerical words at once. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem rayHilbertUpperBound {K E T J S : Type} [Field K] [Field E] [Algebra K E]
    [Fintype T] [Fintype J] (x : T → E) (basis : J → E) (j₀ : J) (one : basis j₀ = 1)
    (y : S → E) (D : MvPolynomial T K) (nonzero : aeval x D ≠ 0)
    (N : S → J → J → MvPolynomial T K)
    (step : ∀ s j, aeval x D * (y s * basis j) = ∑ i, aeval x (N s i j) * basis i)
    (C : ℕ) (Ddeg : D.totalDegree ≤ C) (Ndeg : ∀ s i j, (N s i j).totalDegree ≤ C)
    (n : ℕ) :
    Module.finrank K (Submodule.span K {z : E | ∃ w : List S, w.length ≤ n ∧ (w.map y).prod = z}) ≤
      Fintype.card J * (C*n+1)^(Fintype.card T) := by
  classical
  let A := T → Fin (C*n+1)
  let decode (a : A) : T →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (a j).val)
  let den : E := aeval x D ^ n
  have denNonzero : den ≠ 0 := pow_ne_zero _ nonzero
  let gen (k : J × A) : E := den⁻¹ * (aeval x (monomial (decode k.2) (1 : K)) * basis k.1)
  let U := Submodule.span K (Set.range gen)
  have finite : Module.Finite K U := Module.Finite.span_of_finite K (Set.finite_range gen)
  have contains : {z : E | ∃ w : List S, w.length ≤ n ∧ (w.map y).prod = z} ⊆ U := by
    rintro z ⟨w, length, rfl⟩
    obtain ⟨B, deg, eq⟩ := rayHilbertNumerators x basis j₀ one y D N step C Ddeg Ndeg w n length
    have read (i : J) (a : T →₀ ℕ) (ha : a ∈ (B i).support) : ∀ j, a j ≤ C*n :=
      fun j => (le_degreeOf_of_mem_support j ha).trans ((degreeOf_le_totalDegree _ _).trans (deg i))
    have expanded (i : J) : den⁻¹ * (aeval x (B i) * basis i) ∈ U := by
      have form : den⁻¹ * (aeval x (B i) * basis i) = ∑ a ∈ (B i).support,
          den⁻¹ * (aeval x (monomial a ((B i).coeff a)) * basis i) := by
        conv_lhs => rw [as_sum (B i)]
        simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
      rw [form]
      apply Submodule.sum_mem
      intro a ha
      let a' : A := fun j => ⟨a j, Nat.lt_succ_of_le (read i a ha j)⟩
      have back : decode a' = a := Finsupp.equivFunOnFinite.symm_apply_apply a
      have unitMonomial : monomial a ((B i).coeff a) = MvPolynomial.C ((B i).coeff a) * monomial a 1 := by
        rw [C_mul_monomial, mul_one]
      have part : den⁻¹ * (aeval x (monomial a ((B i).coeff a)) * basis i) =
          (B i).coeff a • gen (i,a') := by
        rw [unitMonomial, map_mul, aeval_C, Algebra.smul_def]
        dsimp only [gen]
        rw [back]
        ring
      rw [part]
      exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self (i,a')))
    have final : (w.map y).prod = ∑ i, den⁻¹ * (aeval x (B i) * basis i) := by
      rw [← Finset.mul_sum, ← eq]
      change _ = den⁻¹ * (den * _)
      rw [← mul_assoc, inv_mul_cancel₀ denNonzero, one_mul]
    rw [final]
    exact U.sum_mem (fun i _ => expanded i)
  have bound : Module.finrank K U ≤ Fintype.card (J × A) := by
    let genU (k : J × A) : U := ⟨gen k, Submodule.subset_span (Set.mem_range_self k)⟩
    apply finrank_le_of_span_eq_top (v := genU)
    apply Submodule.map_injective_of_injective (f := U.subtype) Subtype.val_injective
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    rfl
  exact (Submodule.finrank_mono (Submodule.span_le.mpr contains)).trans
    (bound.trans (by simp [A]))

end ArticleI.Manuscript
