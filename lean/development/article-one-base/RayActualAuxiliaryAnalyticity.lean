import RayActualMonomialEquation
import RayActualCauchyEstimate

/-! Every entry of the actual companion cocycle and of its induced
monomial action is analytic on the disc where the solution is summed. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology BigOperators

set_option autoImplicit false

theorem rayAnalyticCompanionIterate_analyticAlong {J : Type} [Fintype J] [DecidableEq J]
    (q : ℕ) (hq : 2 ≤ q) (R : J → Series) (A : Matrix J J K)
    (conv : ∀ i, Converges (R i)) (z : ℂ → ℂ) (w : ℂ)
    (az : AnalyticAt ℂ z w) (inside : ‖z w‖ < 1) (n : ℕ) (u v : Option J) :
    AnalyticAt ℂ (fun a => rayAnalyticCompanionIterate q R A (z a) n u v) w := by
  induction n generalizing u v with
  | zero => exact analyticAt_const
  | succ n ih =>
    change AnalyticAt ℂ (fun a => (rayAnalyticCompanionIterate q R A (z a) n *
      rayAnalyticCompanionStep R A (z a ^ q^n)) u v) w
    simp only [Matrix.mul_apply]
    apply Finset.analyticAt_fun_sum
    intro j _
    apply (ih u j).mul
    cases j <;> cases v
    · exact analyticAt_const
    · exact analyticAt_const
    · have h : ‖z w ^ q^n‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) inside (pow_ne_zero _ (by omega))
      exact (rayAnalyticSum_analyticOnDisc (R _) (conv _) _ h).comp
        (f := fun a => z a ^ (q^n)) (x := w) (az.pow _)
    · exact analyticAt_const

theorem rayAnalyticBlockMatrix_analyticAlong {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K)
    (conv : ∀ i j, Converges (R i j)) (z : ℂ → I → ℂ) (w : ℂ)
    (az : ∀ i, AnalyticAt ℂ (fun a => z a i) w) (inside : ∀ i, ‖z w i‖ < 1) (n : I → ℕ)
    (u v : Σ i, Option (J i)) :
    AnalyticAt ℂ (fun a => rayAnalyticBlockMatrix q R A (z a) n u v) w := by
  rcases u with ⟨i,u⟩
  rcases v with ⟨j,v⟩
  by_cases same : i = j
  · subst j
    simp only [rayAnalyticBlockMatrix, Matrix.blockDiagonal'_apply_eq]
    exact rayAnalyticCompanionIterate_analyticAlong (q i) (hq i) (R i) (A i) (conv i)
      (fun a => z a i) w (az i) (inside i) (n i) u v
  · simp only [rayAnalyticBlockMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ same]
    exact analyticAt_const

theorem rayMonomialMatrix_analyticAlong {S W : Type} [Fintype S] [AddCommMonoid W]
    (w : S → W) (d : W) [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (B : ℂ → Matrix S S ℂ) (wt : ∀ z, RayWeightPreserving w (B z))
    (x : ℂ) (analytic : ∀ i j, AnalyticAt ℂ (fun z => B z i j) x)
    (u v : RayGradeMonomials w d) :
    AnalyticAt ℂ (fun z => rayMonomialMatrix w d (B z) (wt z) u v) x := by
  classical
  obtain ⟨P, _, formula⟩ := rayMonomialMatrix_entryPolynomial w d u v
  simp_rw [formula]
  conv in P => rw [P.as_sum]
  simp only [eval₂_sum, eval₂_monomial]
  exact Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun j _ => (analytic j.1 j.2).pow _)

theorem rayMatrixProduct_analyticAlong {S : Type} [Fintype S]
    (A B : ℂ → Matrix S S ℂ) (x : ℂ)
    (a : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (b : ∀ i j, AnalyticAt ℂ (fun z => B z i j) x) (u v : S) :
    AnalyticAt ℂ (fun z => (A z * B z) u v) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun j _ => (a u j).mul (b j v)

end ArticleI.Manuscript
