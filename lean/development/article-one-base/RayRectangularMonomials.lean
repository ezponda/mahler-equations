import RayActualMonomialEquation
import RayAnalyticProducts

/-! Padding by the constant coordinate implements the rectangular
Hilbert lower bound without changing the functions being evaluated. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3300000

noncomputable def rayPadRectangular {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (H : ℕ) (u : (Σ i, J i) → Fin (H+1)) :
    RayGradeMonomials (rayBlockWeight (J := fun i => Option (J i)))
      (fun i => Fintype.card (J i)*H) := by
  classical
  let e (i : I) (j : Option (J i)) : ℕ := j.elim
    (Fintype.card (J i)*H - ∑ k : J i, (u ⟨i,k⟩).val) (fun k => (u ⟨i,k⟩).val)
  let a : (Σ i, Option (J i)) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun s => e s.1 s.2)
  refine ⟨a, funext fun i => ?_⟩
  rw [rayBlockWeight_eq_blockDegree]
  change ∑ j : Option (J i), e i j = _
  rw [Fintype.sum_option]
  have sumBound : ∑ k : J i, (u ⟨i,k⟩).val ≤ Fintype.card (J i)*H := by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (J i))) fun k _ => Nat.le_of_lt_succ (u ⟨i,k⟩).isLt)
  change (Fintype.card (J i)*H - ∑ k : J i, (u ⟨i,k⟩).val) + ∑ k : J i, (u ⟨i,k⟩).val = _
  exact Nat.sub_add_cancel sumBound

theorem rayPadRectangular_some {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (H : ℕ) (u : (Σ i, J i) → Fin (H+1))
    (s : Σ i, J i) : (rayPadRectangular H u).val ⟨s.1, some s.2⟩ = (u s).val := rfl

theorem rayPadRectangular_injective {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (H : ℕ) : Function.Injective (rayPadRectangular (J := J) H) := by
  intro u v eq
  funext s
  apply Fin.ext
  exact congrArg (fun a => a.val ⟨s.1, some s.2⟩) eq

theorem rayPadRectangular_value {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (x : ∀ i, J i → Series) (z : I → ℂ)
    (H : ℕ) (u : (Σ i, J i) → Fin (H+1)) :
    rayAnalyticBlockMonomials x z (fun i => Fintype.card (J i)*H) (rayPadRectangular H u) =
      ∏ s : Σ i, J i, rayAnalyticSum (x s.1 s.2) (z s.1) ^ (u s).val := by
  classical
  rw [rayAnalyticBlockMonomials, aeval_def, eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype]
  · rw [Fintype.prod_sigma, Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_option]
    simp only [rayAnalyticBlockVector, rayAnalyticCompanionVector, Option.elim_none, Option.elim_some, one_pow, one_mul]
    exact Finset.prod_congr rfl fun j _ => congrArg (fun n => rayAnalyticSum (x i j) (z i)^n)
      (rayPadRectangular_some H u ⟨i,j⟩)
  · exact fun _ => pow_zero _

end ArticleI.Manuscript
