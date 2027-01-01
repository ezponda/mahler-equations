import RayAuxiliaryRemainderValue
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Extracting coefficients from evaluated tails. The evaluation
points used to extract each coefficient are fixed before the orbit
depth is chosen. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

theorem rayBoundedCoefficient_evalCombination {Y : Type} [Finite Y]
    (D : ℕ) (u : Y →₀ ℕ) :
    ∃ c : (Y → ℂ) →₀ ℂ, ∀ P : MvPolynomial Y ℂ, P.totalDegree ≤ D →
      P.coeff u = c.sum (fun y w => w * MvPolynomial.eval y P) := by
  classical
  let V := restrictTotalDegree Y ℂ D
  let read (y : Y → ℂ) : Module.Dual ℂ V := (aeval y).toLinearMap.comp V.subtype
  let L : Submodule ℂ (Module.Dual ℂ V) := Submodule.span ℂ (Set.range read)
  have annihilator : L.dualCoannihilator = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro P hP
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply MvPolynomial.funext
    intro y
    have zero := (Submodule.mem_dualCoannihilator P).mp hP
      (read y) (Submodule.subset_span (Set.mem_range_self y))
    simpa [read] using zero
  have full : L = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := L),
      annihilator, Submodule.dualAnnihilator_bot]
  let coeff : Module.Dual ℂ V := (lcoeff ℂ u).comp V.subtype
  have member : coeff ∈ L := by rw [full]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp member
  refine ⟨c, fun P degree => ?_⟩
  let p : V := ⟨P, (mem_restrictTotalDegree Y D P).mpr degree⟩
  have exactCoeff := congrArg (fun F : Module.Dual ℂ V => F p) hc
  symm
  simpa only [coeff, read, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
    aeval_eq_eval, lcoeff_apply, p] using exactCoeff

/-- A common degree bound makes pointwise absolute summability
sufficient for absolute summability of each matrix coefficient.
The finite combination may depend on the coefficient and degree
and is independent of the Taylor index. -/
theorem rayTaylorCoefficients_summable {Y Z : Type} [Finite Y] [Fintype Z]
    (Q : (Z →₀ ℕ) → MvPolynomial Y ℂ) (D : ℕ) {r : ℝ} (nonneg : 0 ≤ r)
    (degree : ∀ a, (Q a).totalDegree ≤ D)
    (evaluated : ∀ y, Summable (fun a => ‖MvPolynomial.eval y (Q a)‖ * r^(∑ i, a i))) :
    ∀ u, Summable (fun a => ‖(Q a).coeff u‖ * r^(∑ i, a i)) := by
  classical
  intro u
  obtain ⟨c, extract⟩ := rayBoundedCoefficient_evalCombination D u
  have major : Summable (fun a => ∑ y ∈ c.support, ‖c y‖ * (‖MvPolynomial.eval y (Q a)‖ * r^(∑ i, a i))) :=
    (hasSum_sum fun y _ => ((evaluated y).mul_left ‖c y‖).hasSum).summable
  refine major.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg nonneg _)) fun a => ?_
  rw [extract (Q a) (degree a), Finsupp.sum]
  calc
    _ ≤ (∑ y ∈ c.support, ‖c y * MvPolynomial.eval y (Q a)‖) * r^(∑ i, a i) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg nonneg _)
    _ = _ := by simp only [norm_mul, Finset.sum_mul, mul_assoc]

/-- Passing from the matrix-evaluated absolute series at radius r to
the separate matrix coefficients used by the Taylor-tail bound. -/
theorem rayMvPolynomialSeries_coefficientsAtRadius {Y Z : Type} [Finite Y] [Fintype Z]
    (S : MvPowerSeries Z (MvPolynomial Y K)) (D : ℕ) {r : ℝ} (nonneg : 0 ≤ r)
    (degree : ∀ a, (MvPowerSeries.coeff a S).totalDegree ≤ D)
    (evaluated : ∀ y : Y → ℂ,
      Summable (fun a => ‖rayMvTerm (eval₂Hom embed y) (fun _ => (r : ℂ)) S a‖)) :
    ∀ u, Summable (fun a : Z →₀ ℕ => ‖embed ((MvPowerSeries.coeff a S).coeff u)‖ * r^(∑ i, a i)) := by
  let Q (a : Z →₀ ℕ) := MvPolynomial.map embed (MvPowerSeries.coeff a S)
  have deg (a : Z →₀ ℕ) : (Q a).totalDegree ≤ D := by
    rw [totalDegree, Finset.sup_le_iff]
    intro b hb
    exact (le_totalDegree ((support_map_subset _ _) hb)).trans (degree a)
  have absolute (y : Y → ℂ) :
      Summable (fun a : Z →₀ ℕ => ‖MvPolynomial.eval y (Q a)‖ * r^(∑ i, a i)) := by
    simpa only [rayMvTerm, norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg nonneg, Finset.prod_pow_eq_pow_sum, Q, eval_map, coe_eval₂Hom] using evaluated y
  intro u
  simpa only [Q, coeff_map] using rayTaylorCoefficients_summable Q D nonneg deg absolute u

/-- The actual Taylor remainder has separately summable matrix
coefficients and no orbit coefficient below the prescribed cutoff. -/
theorem rayCompanionAuxiliaryRemainder_coefficients {Z J S : Type}
    [Fintype Z] [DecidableEq Z] [Fintype J] {d : ℕ} (p D : ℕ)
    (τ : J → K) (coord : S → Z) (x : S → Series) (conv : ∀ i, Converges (x i))
    (mon : J → S →₀ ℕ) {r : ℝ} (nonneg : 0 ≤ r) (small : r < 1)
    (P : Fin (d+1) → MvPolynomial (J × J) (MvPolynomial Z K))
    (degree : ∀ j, (P j).totalDegree ≤ D) :
    let g (j : J) := ∏ i ∈ (mon j).support, (rayCoordinateSeries (coord i) (x i))^mon j i
    let F := rayFormalAuxiliaryForm τ g
    let P' (j : Fin (d+1)) := rayAuxiliaryPolynomialSeries (P j)
    let G := (∑ j, P' j * F^(j : ℕ)) - (rayAuxiliaryTruncate p F P' : MvPowerSeries Z _)
    (∀ a, a.degree < p → MvPowerSeries.coeff a G = 0) ∧
      ∀ u, Summable (fun a : Z →₀ ℕ => ‖embed ((MvPowerSeries.coeff a G).coeff u)‖ * r^(∑ i, a i)) := by
  classical
  dsimp only
  let g (j : J) := ∏ i ∈ (mon j).support, (rayCoordinateSeries (coord i) (x i))^mon j i
  let F := rayFormalAuxiliaryForm τ g
  let P' (j : Fin (d+1)) := rayAuxiliaryPolynomialSeries (P j)
  let E := ∑ j, P' j * F^(j : ℕ)
  let G := E - (rayAuxiliaryTruncate p F P' : MvPowerSeries Z _)
  have cut (a : Z →₀ ℕ) (ha : a.degree < p) : MvPowerSeries.coeff a G = 0 :=
    rayAuxiliaryTruncate_remainder p F P' a ha
  have bound (a : Z →₀ ℕ) : (MvPowerSeries.coeff a G).totalDegree ≤ D+d := by
    by_cases lower : a.degree < p
    · simp [cut a lower]
    have uncut := (rayAuxiliaryTruncate_degree (a.degree+1) D
      (Nat.zero_lt_succ _) F (rayFormalAuxiliaryForm_degree τ g) P'
      (fun j => rayAuxiliaryPolynomialSeries_coeff_degree (P j) D (degree j))).2 a
    change ((MvPowerSeries.truncTotal (a.degree+1) E).coeff a).totalDegree ≤ D+d at uncut
    rw [MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_self _)] at uncut
    change (MvPowerSeries.coeff a (E - (MvPowerSeries.truncTotal p E : MvPowerSeries Z _))).totalDegree ≤ D+d
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_zero _ (Nat.le_of_not_gt lower),
      sub_zero]
    exact uncut
  refine ⟨cut, rayMvPolynomialSeries_coefficientsAtRadius G (D+d) nonneg bound ?_⟩
  let z (_ : Z) := (r : ℂ)
  have inside (i : Z) : ‖z i‖ < 1 := by
    simpa only [z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonneg] using small
  let v (j : J) := ∏ i ∈ (mon j).support, (∑' n, term (x i) (z (coord i)) n)^mon j i
  have values (j : J) :
      Summable (fun a => ‖rayMvTerm embed z (g j) a‖) ∧ HasSum (rayMvTerm embed z (g j)) (v j) :=
    rayMvSeries_monomial z coord x conv inside (mon j)
  intro Y
  exact (rayAuxiliaryRemainder_value τ g z Y v values p P).1

end ArticleI.Manuscript
