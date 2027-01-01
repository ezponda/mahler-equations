import RayAuxiliaryExistence
import RayAuxiliarySeriesEvaluation

/-! Evaluation of the exact formal auxiliary remainder on the
polydisc. All sums use absolute convergence. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem rayHasSum_finiteFamily {S A : Type} (s : Finset S) (f : S → A → ℂ) (v : S → ℂ)
    (h : ∀ i ∈ s, Summable (fun a => ‖f i a‖) ∧ HasSum (f i) (v i)) :
    Summable (fun a => ‖∑ i ∈ s, f i a‖) ∧ HasSum (fun a => ∑ i ∈ s, f i a) (∑ i ∈ s, v i) := by
  classical
  have absolute : Summable (fun a => ∑ i ∈ s, ‖f i a‖) :=
    (hasSum_sum fun i hi => (h i hi).1.hasSum).summable
  exact ⟨absolute.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _),
    hasSum_sum fun i hi => (h i hi).2⟩

private theorem rayMvPolynomial_value {Z R : Type} [Fintype Z] [CommRing R]
    (e : R →+* ℂ) (z : Z → ℂ) (P : MvPolynomial Z R) :
    Summable (fun a => ‖rayMvTerm e z (P : MvPowerSeries Z R) a‖) ∧
      HasSum (rayMvTerm e z (P : MvPowerSeries Z R)) (eval₂ e z P) := by
  classical
  have outside (a : Z →₀ ℕ) (ha : a ∉ P.support) :
      rayMvTerm e z (P : MvPowerSeries Z R) a = 0 := by
    simp [rayMvTerm, MvPolynomial.coeff_coe, notMem_support_iff.mp ha]
  have sum : eval₂ e z P = ∑ a ∈ P.support, rayMvTerm e z (P : MvPowerSeries Z R) a := by
    conv_lhs => rw [P.as_sum]
    rw [eval₂_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [eval₂_monomial]
    simp only [rayMvTerm, MvPolynomial.coeff_coe]
    congr 1
    exact (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
      simp only [Finsupp.notMem_support_iff.mp hj, pow_zero])
  refine ⟨?_, ?_⟩
  · have normOutside (a : Z →₀ ℕ) (ha : a ∉ P.support) :
        ‖rayMvTerm e z (P : MvPowerSeries Z R) a‖ = 0 := by rw [outside a ha, norm_zero]
    exact (hasSum_sum_of_ne_finset_zero normOutside).summable
  · rw [sum]
    exact hasSum_sum_of_ne_finset_zero outside

/-- Turn the formal linear form into its analytic expression at
a fixed matrix and a fixed point of the polydisc. -/
theorem rayFormalAuxiliaryForm_value {Z J : Type} [Fintype Z] [Fintype J]
    (τ : J → K) (g : J → MvPowerSeries Z K) (z : Z → ℂ) (Y : J × J → ℂ)
    (v : J → ℂ) (vals : ∀ j, Summable (fun a => ‖rayMvTerm embed z (g j) a‖) ∧
      HasSum (rayMvTerm embed z (g j)) (v j)) :
    let e := eval₂Hom embed Y
    let F := rayFormalAuxiliaryForm τ g
    let value := ∑ ij : J × J, (Y ij * embed (τ ij.1)) * v ij.2
    Summable (fun a => ‖rayMvTerm e z F a‖) ∧ HasSum (rayMvTerm e z F) value := by
  dsimp only
  let c (ij : J × J) := Y ij * embed (τ ij.1)
  have terms : rayMvTerm (eval₂Hom embed Y) z (rayFormalAuxiliaryForm τ g) =
      fun a => ∑ ij : J × J, c ij * rayMvTerm embed z (g ij.2) a := by
    funext a
    unfold rayMvTerm
    rw [rayFormalAuxiliaryForm_coeff, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij _
    simp [c, mul_assoc]
  rw [terms]
  apply rayHasSum_finiteFamily
  intro ij _
  exact ⟨by
    simp only [norm_mul]
    exact (vals ij.2).1.mul_left _, (vals ij.2).2.mul_left _⟩

/-- The untruncated auxiliary and its Taylor remainder evaluate to
the expected expressions for the very tuple constructed in the
quotient. The remainder is exhausted by the degree truncation. -/
theorem rayAuxiliaryRemainder_value {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J]
    (τ : J → K) (g : J → MvPowerSeries Z K) (z : Z → ℂ) (Y : J × J → ℂ)
    (v : J → ℂ) (vals : ∀ j, Summable (fun a => ‖rayMvTerm embed z (g j) a‖) ∧
      HasSum (rayMvTerm embed z (g j)) (v j)) {d : ℕ} (p : ℕ)
    (P : Fin (d+1) → MvPolynomial (J × J) (MvPolynomial Z K)) :
    let e := eval₂Hom embed Y
    let F := rayFormalAuxiliaryForm τ g
    let value := ∑ ij : J × J, (Y ij * embed (τ ij.1)) * v ij.2
    let trunc := rayAuxiliaryTruncate p F (fun j => rayAuxiliaryPolynomialSeries (P j))
    let S := (∑ j, rayAuxiliaryPolynomialSeries (P j) * F^(j : ℕ)) -
      (trunc : MvPowerSeries Z (MvPolynomial (J × J) K))
    let analyticValue := (∑ j : Fin (d+1), eval₂ e z (commAlgEquiv K (J × J) Z (P j)) * value^(j : ℕ)) -
      eval₂ e z trunc
    Summable (fun a => ‖rayMvTerm e z S a‖) ∧ HasSum (rayMvTerm e z S) analyticValue := by
  classical
  dsimp only
  let e := eval₂Hom embed Y
  let F := rayFormalAuxiliaryForm τ g
  let value := ∑ ij : J × J, (Y ij * embed (τ ij.1)) * v ij.2
  obtain ⟨af, hf⟩ := rayFormalAuxiliaryForm_value τ g z Y v vals
  have powers (j : ℕ) :
      Summable (fun a => ‖rayMvTerm e z (F^j) a‖) ∧ HasSum (rayMvTerm e z (F^j)) (value^j) := by
    induction j with
    | zero =>
      simpa only [pow_zero, MvPolynomial.coe_one, eval₂_one] using
        rayMvPolynomial_value e z (1 : MvPolynomial Z (MvPolynomial (J × J) K))
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact rayMvSeries_mul e z ih.1 af ih.2 hf
  let Q (j : Fin (d+1)) := commAlgEquiv K (J × J) Z (P j)
  let term (j : Fin (d+1)) := rayMvTerm e z ((Q j : MvPowerSeries Z _) * F^(j : ℕ))
  let valueJ (j : Fin (d+1)) := eval₂ e z (Q j) * value^(j : ℕ)
  have termEval (j : Fin (d+1)) :
      Summable (fun a => ‖term j a‖) ∧ HasSum (term j) (valueJ j) :=
    rayMvSeries_mul e z (rayMvPolynomial_value e z (Q j)).1 (powers j).1
      (rayMvPolynomial_value e z (Q j)).2 (powers j).2
  obtain ⟨asum, hsum⟩ := rayHasSum_finiteFamily Finset.univ term valueJ fun j _ => termEval j
  let trunc := rayAuxiliaryTruncate p F (fun j => rayAuxiliaryPolynomialSeries (P j))
  obtain ⟨atrunc, htrunc⟩ := rayMvPolynomial_value e z trunc
  let polynomialSeries (j : Fin (d+1)) : MvPowerSeries Z (MvPolynomial (J × J) K) := Q j
  let S := (∑ j, polynomialSeries j * F^(j : ℕ)) -
    (trunc : MvPowerSeries Z (MvPolynomial (J × J) K))
  have terms : rayMvTerm e z S =
      fun a => (∑ j, term j a) - rayMvTerm e z (trunc : MvPowerSeries Z _) a := by
    funext a
    unfold rayMvTerm
    change e (MvPowerSeries.coeff a S) * _ = _
    dsimp only [S, term, rayMvTerm]
    rw [map_sub, map_sub, sub_mul, map_sum, map_sum, Finset.sum_mul]
  change Summable (fun a => ‖rayMvTerm e z S a‖) ∧
    HasSum (rayMvTerm e z S) ((∑ j, valueJ j) - eval₂ e z trunc)
  rw [terms]
  exact ⟨(asum.add atrunc).of_nonneg_of_le (fun _ => norm_nonneg _) fun a => norm_sub_le _ _,
    hsum.sub htrunc⟩

end ArticleI.Manuscript
