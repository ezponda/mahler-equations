import RayActualAuxiliaryAnalyticity
import RayActualAnchorEvaluation

/-! The normalized scalar form is a holomorphic germ before choosing
the fixed line. Its centre value is the given numerical relation. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

theorem rayAnalyticBlockMonomials_analytic {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} (x : ∀ i, J i → Series) (conv : ∀ i j, Converges (x i j))
    (z : I → ℂ) (inside : ∀ i, ‖z i‖ < 1) (d : I → ℕ)
    (j : RayGradeMonomials (rayBlockWeight (J := fun i => Option (J i))) d) :
    AnalyticAt ℂ (fun u => rayAnalyticBlockMonomials x u d j) z := by
  classical
  have values (s : Σ i, Option (J i)) :
      AnalyticAt ℂ (fun u => rayAnalyticBlockVector x u s) z := by
    rcases s with ⟨i,_ | j⟩
    · exact analyticAt_const
    · let p : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
      exact (rayAnalyticSum_analyticOnDisc (x i j) (conv i j) _ (inside i)).comp
        (f := fun u : I → ℂ => u i) (x := z) (p.analyticAt z)
  simp only [rayAnalyticBlockMonomials, aeval_def, eval₂_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.analyticAt_fun_prod _ fun s _ => (values s).pow _

theorem rayNormalizedForm_analytic {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)]
    (x : ∀ i, J i → Series) (conv : ∀ i j, Converges (x i j))
    (z : I → ℂ) (inside : ∀ i, ‖z i‖ < 1) (d : I → ℕ) :
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    ∀ (τ : L → K) (N : (I → ℂ) → Matrix L L ℂ),
      (∀ i j, AnalyticAt ℂ (fun a => N a i j) z) →
      AnalyticAt ℂ (fun a => rayAuxiliaryForm (embed ∘ τ) (N a) (rayAnalyticBlockMonomials x a d)) z := by
  dsimp only
  intro τ N analytic
  let L := RayGradeMonomials (rayBlockWeight (J := fun i => Option (J i))) d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  simp_rw [rayAuxiliaryForm_sum]
  exact Finset.analyticAt_fun_sum _ fun ij _ => ((analytic ij.1 ij.2).mul analyticAt_const).mul
    (rayAnalyticBlockMonomials_analytic x conv z inside d ij.2)

theorem rayNormalizedForm_centreZero {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (x R : ∀ i, J i → Series)
    (A : ∀ i, Matrix (J i) (J i) K) (conv : ∀ i j, Converges (x i j)) (convR : ∀ i j, Converges (R i j))
    (eqs : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l))
    (α : K) (disc : InDisc α) (s d : I → ℕ) :
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let ξ := rayBlockOrbitPoint q α s
    let z := rayBlockOrbitPoint q α 0
    let B := rayAnalyticBlockMatrix q R A z s
    let wtB : RayWeightPreserving w B := rayAnalyticBlockMatrix_weight q R A z s
    ∀ (τ : L → K), dotProduct (embed ∘ τ) (rayAnalyticBlockMonomials x z d) = 0 →
      rayAuxiliaryForm (embed ∘ τ) (rayMonomialMatrix w d B wtB) (rayAnalyticBlockMonomials x ξ d) = 0 := by
  dsimp only
  intro τ numerical
  let L := RayGradeMonomials (rayBlockWeight (J := fun i => Option (J i))) d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  have eq := rayAnalyticMonomialEquation q hq x R A conv convR eqs (rayBlockOrbitPoint q α 0)
    (rayOrbitPoint_inside q 0 α disc hq) s d
  rw [rayCoordinateAdvance_point, zero_add] at eq
  exact rayAuxiliaryForm_propagate _ _ _ _ eq numerical

theorem rayMonomialMatrix_analyticAmbient {S W D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [Fintype S] [AddCommMonoid W]
    (w : S → W) (d : W) [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (B : D → Matrix S S ℂ) (wt : ∀ z, RayWeightPreserving w (B z))
    (x : D) (analytic : ∀ i j, AnalyticAt ℂ (fun z => B z i j) x)
    (u v : RayGradeMonomials w d) :
    AnalyticAt ℂ (fun z => rayMonomialMatrix w d (B z) (wt z) u v) x := by
  classical
  obtain ⟨P, _, formula⟩ := rayMonomialMatrix_entryPolynomial w d u v
  simp_rw [formula]
  conv in P => rw [P.as_sum]
  simp only [eval₂_sum, eval₂_monomial]
  exact Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun j _ => (analytic j.1 j.2).pow _)

theorem rayMatrixProduct_analyticAmbient {S D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [Fintype S]
    (A B : D → Matrix S S ℂ) (x : D)
    (a : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (b : ∀ i j, AnalyticAt ℂ (fun z => B z i j) x) (u v : S) :
    AnalyticAt ℂ (fun z => (A z * B z) u v) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun j _ => (a u j).mul (b j v)

end ArticleI.Manuscript
