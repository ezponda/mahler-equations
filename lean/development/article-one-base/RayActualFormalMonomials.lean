import RayActualAuxiliaryAnalyticity
import RayAuxiliaryFieldForm

/-! The series giving the monomial values include the constant
homogenizing coordinates. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

noncomputable def rayAnalyticAugmentedSeries {I : Type} {J : I → Type}
    (x : ∀ i, J i → Series) (j : Σ i, Option (J i)) : Series :=
  j.2.elim 1 (x j.1)

theorem rayAnalyticAugmentedSeries_converges {I : Type} {J : I → Type}
    (x : ∀ i, J i → Series) (conv : ∀ i j, Converges (x i j)) (j : Σ i, Option (J i)) :
    Converges (rayAnalyticAugmentedSeries x j) := by
  rcases j with ⟨i,_ | j⟩
  · intro z _
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [rayAnalyticAugmentedSeries, term, PowerSeries.coeff_one, hn]
  · exact conv i j

theorem rayAnalyticAugmentedSeries_rational {I : Type} {J : I → Type}
    (x : ∀ i, J i → Series) (rat : ∀ i j, rationalCoefficients (x i j)) (j : Σ i, Option (J i)) :
    rationalCoefficients (rayAnalyticAugmentedSeries x j) := by
  rcases j with ⟨i,_ | j⟩
  · intro n
    by_cases h : n = 0
    · subst n
      exact ⟨1, by simp [rayAnalyticAugmentedSeries, PowerSeries.coeff_one]⟩
    · exact ⟨0, by simp [rayAnalyticAugmentedSeries, PowerSeries.coeff_one, h]⟩
  · exact rat i j

private theorem rayAnalyticAugmentedSeries_value {I : Type} {J : I → Type}
    (x : ∀ i, J i → Series) (z : I → ℂ) (j : Σ i, Option (J i)) :
    (∑' n, term (rayAnalyticAugmentedSeries x j) (z j.1) n) = rayAnalyticBlockVector x z j := by
  rcases j with ⟨i,_ | j⟩
  · have eq : term (rayAnalyticAugmentedSeries x ⟨i,none⟩) (z i) =
        fun n => if n = 0 then 1 else 0 := by
      funext n
      by_cases h : n = 0
      · subst n
        simp [rayAnalyticAugmentedSeries, term, PowerSeries.coeff_one]
      · simp [rayAnalyticAugmentedSeries, term, PowerSeries.coeff_one, h]
    rw [eq, tsum_eq_single 0 (fun n nh => if_neg nh)]
    simp [rayAnalyticBlockVector, rayAnalyticCompanionVector]
  · rfl

theorem rayActualFormalMonomials_sum {I : Type} [Fintype I] [DecidableEq I] {J : I → Type}
    (x : ∀ i, J i → Series) (conv : ∀ i j, Converges (x i j))
    (z : I → ℂ) (inside : ∀ i, ‖z i‖ < 1) (d : I → ℕ)
    (a : RayGradeMonomials (rayBlockWeight (J := fun i => Option (J i))) d) :
    let g := ∏ j ∈ a.val.support,
      (rayCoordinateSeries j.1 (rayAnalyticAugmentedSeries x j))^a.val j
    Summable (fun b => ‖rayMvTerm embed z g b‖) ∧
      HasSum (rayMvTerm embed z g) (rayAnalyticBlockMonomials x z d a) := by
  dsimp only
  have sum := rayMvSeries_monomial z (fun j : Σ i, Option (J i) => j.1)
    (rayAnalyticAugmentedSeries x) (rayAnalyticAugmentedSeries_converges x conv) inside a.val
  refine ⟨sum.1, ?_⟩
  convert sum.2 using 1
  unfold rayAnalyticBlockMonomials
  simp only [aeval_def, eval₂_monomial, map_one, one_mul, Finsupp.prod,
    rayAnalyticAugmentedSeries_value]

end ArticleI.Manuscript
