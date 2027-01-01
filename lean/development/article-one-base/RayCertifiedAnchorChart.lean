import RayHolomorphicLocalization
import RayAuxiliaryAnchorField

/-! The normalized anchor retains the common algebraic chart
used for the coefficients of the lifted relation. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem rayCertifiedAnchorChart {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (subspace : RationalPadicSubspaceTheorem)
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i^m ≠ q j^n)
    (k : I → ℕ → ℕ) (E : ℕ) (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℕ) (hb : 2 ≤ b) {W : Set ℕ} (many : RayPiecewiseSyndetic W)
    (C : Matrix (Sigma U) (Sigma U) (AlgebraicClosure (FractionRing (MvPolynomial I K))))
    (cn : C.det ≠ 0)
    (L : Ideal (MvPolynomial (Sigma U × Sigma U) (RayOrbitRing q (1/(b:K)))))
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q (1/(b:K))))
    (unit : ∀ s, (rayEvaluatedBlockTrajectory M s).det ≠ 0)
    (transport :
      let F := FractionRing (MvPolynomial I K)
      let e := (algebraMap F (AlgebraicClosure F)).comp (rayOrbitToFraction q (1/(b:K)))
      ∀ t ∈ W, ∀ u ∈ W, t ≤ u →
        let d (i : I) := k i u - k i t
        ∀ Q ∈ L, eval₂Hom (e.comp (rayAdvanceRegular q d (1/(b:K))))
          (fun ij => (C * (rayRegularBlockMatrix M d).map e) ij.1 ij.2) Q = 0)
    (ρ : ℝ) (hp : 0 < ρ) (N : ℕ) :
    let α : K := 1/(b:K)
    ∃ (t : ℕ) (φ : (I → ℂ) → ℂ) (Ψ : (I → ℂ) → Matrix (Sigma U) (Sigma U) ℂ)
      (g gInv : Matrix (Sigma U) (Sigma U) K),
      t ∈ W ∧ N ≤ t ∧
      let x₀ := rayBlockOrbitPoint q α (fun i => k i t)
      let coeff := (rayBranchAnalytic x₀ φ).comp (rayOrbitBranchLocalization q α (fun i => k i t))
      let germΨ : Matrix (Sigma U) (Sigma U) (Germ (𝓝 x₀) ℂ) := fun i j => Germ.ofFun (fun x => Ψ x i j)
      (∀ i, ‖x₀ i‖ < ρ) ∧ (∀ i j, AnalyticAt ℂ (fun x => Ψ x i j) x₀) ∧
      g*gInv = 1 ∧ gInv*g = 1 ∧ g.map embed * Ψ x₀ = rayEvaluatedBlockTrajectory M (fun i => k i t) ∧
      (∃ (P : Polynomial (MvPolynomial I K)) (D : MvPolynomial I K)
        (B : Matrix (Sigma U) (Sigma U) (Polynomial (MvPolynomial I K))),
        P ≠ 0 ∧ eval₂ embed x₀ D ≠ 0 ∧ AnalyticAt ℂ φ x₀ ∧
        (∀ᶠ z in 𝓝 x₀, Polynomial.eval₂RingHom (eval₂Hom embed z) (φ z) P = 0) ∧
        ∀ z, Ψ z = (eval₂ embed z D)⁻¹ • B.map (Polynomial.eval₂RingHom (eval₂Hom embed z) (φ z))) ∧
      ∀ u ∈ W, t ≤ u →
        let d (i : I) := k i u - k i t
        ∀ Q ∈ L, eval₂Hom (coeff.comp (rayAdvanceRegular q d α))
          (fun ij => (germΨ * (rayRegularBlockMatrix M d).map coeff) ij.1 ij.2) Q = 0 := by
  let α : K := 1/(b:K)
  obtain ⟨π, P, a, D, B, an, _, clear, rep, t, y, φ, ht, htN, size, dn, analytic, atφ, simple, branch,
    entries, determinant⟩ :=
    reciprocalRay_analyticMatrixRealization subspace q hq independent k E error b hb many C cn ρ hp N
  let s (i : I) := k i t
  let x₀ := rayBlockOrbitPoint q α s
  let β (i : I) := α^(q i^s i)
  have anchorEq : x₀ = fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t) := by
    funext i
    change embed ((1 / (b : K)) ^ (q i ^ k i t)) = _
    rw [one_div, map_pow, map_inv₀, map_natCast]
  let Ψ (x : I → ℂ) : Matrix (Sigma U) (Sigma U) ℂ :=
    (eval₂ embed x D)⁻¹ • B.map (Polynomial.eval₂RingHom (eval₂Hom embed x) (φ x))
  let T := (rayRegularBlockMatrix M s).map (rayOrbitAlgebraicValue q α 0)
  have numeric : T.map embed = rayEvaluatedBlockTrajectory M s := by
    unfold rayEvaluatedBlockTrajectory
    rw [Matrix.map_map]
    change (rayRegularBlockMatrix M s).map (embed.comp (rayOrbitAlgebraicValue q α 0)) = _
    rw [rayOrbitAlgebraicValue_embed]
    exact rayRegularBlockMatrix_eval M 0 s
  have detT : T.det ≠ 0 := by
    intro zero
    apply unit s
    rw [← numeric]
    change (embed.mapMatrix T).det = 0
    rw [← embed.map_det, zero, map_zero]
  have atBranch : φ x₀ = y := by rwa [anchorEq]
  have simpleAt : (P.map (eval₂Hom embed (fun i => embed (β i)))).derivative.eval y ≠ 0 := by
    change (P.map (eval₂Hom embed x₀)).derivative.eval y ≠ 0
    rwa [anchorEq]
  have rootAt : (P.map (eval₂Hom embed (fun i => embed (β i)))).eval y = 0 := by
    change (P.map (eval₂Hom embed x₀)).eval y = 0
    rw [← atBranch, anchorEq]
    exact branch.self_of_nhds
  obtain ⟨g, inv, ginv, invg, normalization⟩ :=
    rayAnchorGauge_inField β P y simpleAt rootAt B D T detT (by
      change ((eval₂ embed x₀ D)⁻¹ • B.map (Polynomial.eval₂RingHom (eval₂Hom embed x₀) y)).det ≠ 0
      rw [← atBranch, anchorEq]
      exact determinant)
  have normalized : g.map embed * Ψ x₀ = rayEvaluatedBlockTrajectory M s := by
    rw [← numeric]
    change _ = T.map embed at normalization
    rw [← atBranch] at normalization
    exact normalization
  refine ⟨t, φ, Ψ, g, inv, ht, htN, ?_, ?_, ginv, invg, normalized, ?_, ?_⟩
  · intro i
    change ‖x₀ i‖ < ρ
    rw [anchorEq]
    exact size i
  · intro i j
    change AnalyticAt ℂ (fun x => Ψ x i j) x₀
    rw [anchorEq]
    exact entries i j
  · have pn : P ≠ 0 := by
      intro zero
      rw [zero, Polynomial.map_zero] at clear
      have pn : minpoly (FractionRing (MvPolynomial I K)) π ≠ 0 :=
        minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := FractionRing (MvPolynomial I K)) π)
      have nonzero : algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) a ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr an
      exact (mul_ne_zero (Polynomial.C_ne_zero.mpr nonzero) pn) clear.symm
    have d0 : eval₂ embed x₀ D ≠ 0 := by rwa [anchorEq]
    have ana : AnalyticAt ℂ φ x₀ := by rwa [anchorEq]
    have localRoot : ∀ᶠ x in 𝓝 x₀, Polynomial.eval₂RingHom (eval₂Hom embed x) (φ x) P = 0 := by
      filter_upwards [show ∀ᶠ x in 𝓝 x₀,
        (P.map (eval₂Hom embed x)).eval (φ x) = 0 from by rwa [anchorEq]] with x hx
      exact (Polynomial.eval_map (f := eval₂Hom embed x) (p := P) (φ x)).symm.trans hx
    exact ⟨P, D, B, pn, d0, ana, localRoot, fun _ => rfl⟩
  · intro u hu before
    dsimp only
    intro Q hQ
    have hn : eval₂ embed x₀ D ≠ 0 := by rwa [anchorEq]
    have ana : AnalyticAt ℂ φ x₀ := by rwa [anchorEq]
    have localRoot : ∀ᶠ x in 𝓝 x₀, (P.map (eval₂Hom embed x)).eval (φ x) = 0 := by
      rwa [anchorEq]
    exact rayAnalyticMatrix_transport q s (fun i => k i u-k i t) α π φ ana P a D an hn
      clear localRoot B C rep _ Q (transport t ht u hu before Q hQ)

end ArticleI.Manuscript
