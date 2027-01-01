import RayCompanionRelationsWithHeight
import RayActualAlgebraicPullback
import RayCertifiedWeightBranch
import RayActualAuxiliaryFieldData
import RayActualGermVanishing
import RayActualPullback

/-! The auxiliary lift for the original reciprocal companion
systems has regular algebraic coefficients at the prescribed point. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem reciprocalAlgebraicMonomialLift (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i^m ≠ q j^n)
    (f : ∀ i, J i → Series) (sys : ∀ i, RegularRaySystem (q i) (f i))
    (b : ℕ) (hb : 2 ≤ b) (d : I → ℕ) :
    let α : K := 1/(b:K)
    let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
    let x (i : I) (j : T i) := V (q i ^ j.2.val) (f i j.1)
    let w := rayBlockWeight (J := fun i => Option (T i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let z₀ := rayBlockOrbitPoint q α 0
    ∀ [Nonempty L] (τ : L → K),
      dotProduct (embed ∘ τ) (rayAnalyticBlockMonomials x z₀ d) = 0 →
      let coeff := rayAlgebraicGermEmbedding z₀
      let special := (rayAnalyticGermAtPoint z₀).comp (rayAlgebraicAnalyticRing z₀).subtype
      ∃ V : Matrix L L (rayAlgebraicAnalyticRing z₀),
        V.map special = 1 ∧
        rayAuxiliaryForm (fun i => Germ.ofFun (fun _ => embed (τ i))) (V.map coeff)
          (fun i => Germ.ofFun (fun z => rayAnalyticBlockMonomials x z d i)) = 0 := by
  dsimp only
  intro inhabited τ relation
  let α : K := 1/(b:K)
  let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
  letI : ∀ i, DecidableEq (T i) := fun _ => Classical.decEq _
  let S := Σ i, Option (T i)
  let x (i : I) (j : T i) := V (q i ^ j.2.val) (f i j.1)
  let R (i : I) := (sys i).forcing
  let A (i : I) := (sys i).matrix
  let w := rayBlockWeight (J := fun i => Option (T i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  letI : Nonempty L := inhabited
  have disc : InDisc α := reciprocalDisc hb
  obtain ⟨M, y, ones, actual, eq, law, ⟨B, r, same, sums, numeric⟩,
    ⟨F, ffin, arithmetic, Q, clear, exactArithmetic, weightArithmetic, q1, arithBounds⟩,
    k, E, kp, monotone, error, lattice, U, C, hU, cn, stable, member, W, sub, hW, transport⟩ :=
    reciprocalCompanionOrbitRelationsWithHeight subspace q hq independent f sys b hb
  have canonical : M = fun i => rayRegularOrbitIterate q α i (B i) := funext same
  subst M
  let M i := rayRegularOrbitIterate q α i (B i)
  let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (fun i => k i t)
  let traj (t : ℕ) := rayEvaluatedBlockTrajectory M (fun i => k i t)
  let raw (t : ℕ) (ij : S × S) := traj t ij.1 ij.2
  have determinant (s : I → ℕ) : (rayEvaluatedBlockTrajectory M s).det ≠ 0 := by
    have read := rayAnalyticBlockMatrix_atOrbit q hq α disc R A (fun i => (sys i).allowed)
      B r sums numeric 0 s
    change rayAnalyticBlockMatrix q R A (rayBlockOrbitPoint q α 0) s =
      rayEvaluatedBlockTrajectory M s at read
    rw [← read]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (rayAnalyticBlockMatrix_isUnit q R A (fun i => (sys i).invertible) _ _)).ne_zero
  have scalar (P : MvPolynomial I K) (pn : P ≠ 0) : ∀ᶠ t : ℕ in atTop,
      eval₂ embed (rayBlockOrbitPoint q α (fun i => k i t)) P ≠ 0 := by
    have large : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have read := scalarAlgebraicPolynomialEventuallyNonzero subspace q hq independent k E error
      ((b : ℝ)⁻¹) (inv_pos.mpr (zero_lt_one.trans large)) (inv_lt_one_of_one_lt₀ large) P pn
    filter_upwards [read] with t ht
    have point : rayBlockOrbitPoint q α (fun i => k i t) =
        fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t) := by
      funext i
      change embed ((1/(b:K)) ^ (q i ^ k i t)) = _
      rw [one_div, map_pow, map_inv₀, map_natCast]
    rw [point]
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using ht
  have separates (P : MvPolynomial I K) (pn : P ≠ 0) :
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0 := by
    obtain ⟨t, ht⟩ := (scalar P pn).exists
    exact ⟨fun i => k i t, ht⟩
  obtain ⟨t₀, φ, Ψ, g, gi, ht₀, _, size, analyticΨ, ggi, gig, fixed, chartData, moved⟩ :=
    rayCertifiedAnchorChart subspace q hq independent k E error b hb hW C cn
      (orbitRelationIdeal ev raw U) M determinant transport (1/2) (by norm_num) 0
  let s (i : I) := k i t₀
  let ξ := rayBlockOrbitPoint q α s
  let coeff := rayOrbitAnalyticCoefficients q s α φ
  have zeroBlock : rayRegularBlockMatrix M (0 : I → ℕ) = 1 := by
    change Matrix.blockDiagonal' (fun i => M i 0) = _
    change (Matrix.blockDiagonal'RingHom (fun i => Option (T i)) (RayOrbitRing q α)) 1 = _
    exact map_one _
  have centred : ∀ P ∈ orbitRelationIdeal ev raw U,
      eval₂Hom coeff (fun ij => Germ.ofFun (l := 𝓝 ξ) (fun z => Ψ z ij.1 ij.2)) P = 0 := by
    intro P hP
    have atZero := moved t₀ ht₀ le_rfl P hP
    have depthZero : (fun i => k i t₀-k i t₀) = (0 : I → ℕ) := by funext i; simp
    rw [depthZero, zeroBlock] at atZero
    let ψ : Matrix S S (Germ (𝓝 ξ) ℂ) := fun i j => Germ.ofFun (fun z => Ψ z i j)
    change eval₂Hom (coeff.comp (rayAdvanceRegular q 0 α)) (fun ij : S × S =>
      (ψ * (1 : Matrix S S (RayOrbitRing q α)).map coeff) ij.1 ij.2) P = 0 at atZero
    have one : (1 : Matrix S S (RayOrbitRing q α)).map coeff = 1 := coeff.mapMatrix.map_one
    rw [one, mul_one, rayAdvanceRegular_zero q α separates, RingHom.comp_id] at atZero
    exact atZero
  let weight (t : ℕ) : RayWeightPreserving w (traj t) := rayBlockDiagonal_preservesDegree
    (fun i => (M i (k i t)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))
  obtain ⟨Ψ', weightΨ, germs, valueΨ⟩ := rayCertifiedWeightBranch ξ w Ψ ev traj weight U coeff centred
  have analyticΨ' (i j : S) : AnalyticAt ℂ (fun z => Ψ' z i j) ξ :=
    (analyticΨ i j).congr (germs.mono fun z equal => congrFun (congrFun equal i) j)
  have matrixGerms : (fun i j : S => Germ.ofFun (l := 𝓝 ξ) (fun z => Ψ z i j)) =
      (fun i j : S => Germ.ofFun (l := 𝓝 ξ) (fun z => Ψ' z i j)) := by
    funext i j
    exact Germ.coe_eq.mpr (germs.mono fun z equal => congrFun (congrFun equal i) j)
  let T₀ := (arithmetic s).map F.subtype
  have matrixT₀ : T₀.map embed = traj t₀ := exactArithmetic s
  let S₀ := gi * T₀
  have matrixS₀ : S₀.map embed = Ψ' ξ := by
    change (gi * T₀).map embed = Ψ' ξ
    change g.map embed * Ψ ξ = traj t₀ at fixed
    rw [Matrix.map_mul, matrixT₀, ← valueΨ, ← fixed]
    have inv : gi.map embed * g.map embed = 1 := by
      exact (embed.mapMatrix.map_mul gi g).symm.trans (by rw [gig, map_one])
    rw [← mul_assoc, inv, one_mul]
  have wtT₀ : RayWeightPreserving w T₀ := by
    intro i j ne
    apply embed.injective
    change (T₀.map embed) i j = embed 0
    rw [matrixT₀, weight t₀ i j ne, map_zero]
  have wtS₀ : RayWeightPreserving w S₀ := by
    intro i j ne
    apply embed.injective
    change (S₀.map embed) i j = embed 0
    rw [matrixS₀, weightΨ ξ i j ne, map_zero]
  have sUnit : IsUnit S₀ := by
    have hot : IsUnit T₀.det := isUnit_iff_ne_zero.mpr (fun zero => determinant s (by
      change (traj t₀).det = 0
      rw [← matrixT₀]
      change (embed.mapMatrix T₀).det = 0
      rw [← embed.map_det, zero, map_zero]))
    exact (IsUnit.of_mul_eq_one g gig).mul ((Matrix.isUnit_iff_isUnit_det _).mpr hot)
  have multiply : g*S₀ = T₀ := by simp only [S₀, ← mul_assoc, ggi, one_mul]
  obtain ⟨G, Gi, GGi, GiG, normalize⟩ := rayMonomialGauge_normalize w d S₀ T₀ wtS₀ wtT₀ g gi ggi gig multiply sUnit
  have normalized : G.map embed * rayMonomialMatrix w d (Ψ' ξ) (weightΨ ξ) =
      rayMonomialMatrix w d (traj t₀) (weight t₀) := by
    have congrMatrix {V B : Matrix S S ℂ} (h : V = B)
        (v : RayWeightPreserving w V) (b : RayWeightPreserving w B) :
        rayMonomialMatrix w d V v = rayMonomialMatrix w d B b := by subst B; rfl
    have sg := (rayMonomialMatrix_map w d S₀ wtS₀ embed).trans
      (congrMatrix matrixS₀ _ (weightΨ ξ))
    have tg := (rayMonomialMatrix_map w d T₀ wtT₀ embed).trans
      (congrMatrix matrixT₀ _ (weight t₀))
    rw [← sg, ← tg, ← Matrix.map_mul, normalize]
  obtain ⟨arithMon, ex, B₀, read, B1, bounds⟩ := rayCertifiedMonomialHeight M F arithmetic Q clear
    exactArithmetic weightArithmetic q1 arithBounds d
  let depth (t T : ℕ) := ∀ i, q i ^ k i t ≤ T
  let entries (t : ℕ) := arithMon (fun i => k i t)
  let denominator (t : ℕ) := clear (fun i => k i t)^ex
  have integrality (t : ℕ) := (bounds (fun i => k i t))
  have height (t T : ℕ) (ht : depth t T) (σ : F →ₐ[ℚ] ℂ) :
      ‖σ (denominator t)‖ ≤ B₀*(Q^T)^ex ∧
        ∀ i j, ‖σ (denominator t * entries t i j)‖ ≤ B₀*(Q^T)^ex := by
    obtain ⟨boundD, boundN⟩ := (integrality t).2.2.2 T ht σ
    exact ⟨boundD.trans (le_mul_of_one_le_left (by positivity) B1), boundN⟩
  obtain ⟨F', f'fin, G', Gi', rows, D', FF, mapG, mapGi, hGGi, hGiG, linear, form, evaluate, ints, ht⟩ :=
    rayActualAuxiliaryFieldData F ffin τ G Gi GGi GiG entries denominator Q B₀ ex
      (fun t => ⟨(integrality t).1, (integrality t).2.1, (integrality t).2.2.1⟩) depth height
      (fun j : S => j.1) (rayAnalyticAugmentedSeries x)
      (rayAnalyticAugmentedSeries_rational x (fun i => (sys i).rationalSeries))
      (fun j : L => j.val)
  letI : NumberField F' := { to_finiteDimensional := f'fin }
  let σ : F' →ₐ[ℚ] ℂ := (IsScalarTower.toAlgHom ℚ K ℂ).comp F'.val
  have agree : σ.toRingHom = embed.comp F'.subtype := rfl
  have norm' : G'.map (embed.comp F'.subtype) * rayMonomialMatrix w d (Ψ' ξ) (weightΨ ξ) =
      rayMonomialMatrix w d (traj t₀) (weight t₀) := by
    change (G'.map F'.subtype).map embed * _ = _
    rw [mapG]
    exact normalized
  have allRows (t : ℕ) (ij : L × L) :
      σ (rows t ij.1 ij.2) = rayMonomialMatrix w d (traj t) (weight t) ij.1 ij.2 :=
    congrFun (congrFun ((evaluate t).trans (read (fun i => k i t))) ij.1) ij.2
  let N (z : I → ℂ) := G'.map (embed.comp F'.subtype) * rayMonomialMatrix w d (Ψ' z) (weightΨ z)
  have vanish :
      ∀ᶠ z in 𝓝 ξ, rayAuxiliaryForm (embed ∘ τ) (N z) (rayAnalyticBlockMonomials x z d) = 0 := by
    apply rayActualGermVanishing F'.subtype σ agree b hb Q B₀ q1 B1 ex q hq x R A
      (fun i => (sys i).absolutelyConvergent) (fun i => (sys i).allowed) (fun i => (sys i).seriesEquation)
      k monotone E error t₀ hU hW sub (1/2) (by norm_num) (by norm_num) Ψ' weightΨ d size analyticΨ'
      B r sums numeric law scalar stable φ _ τ G' Gi' hGGi hGiG norm' relation
      (fun t ij => rows t ij.1 ij.2) D' allRows
      (fun t => ⟨(ints t).1, (ints t).2.1, fun ij => (ints t).2.2 ij.1 ij.2⟩)
      (fun t T valid σ => ⟨(ht t T valid σ).1, fun ij => (ht t T valid σ).2 ij.1 ij.2⟩) FF linear form
    intro t htW later
    dsimp only
    intro P member
    have result := moved t htW later P member
    rw [matrixGerms] at result
    exact result
  have represented : Nonempty (RayAnalyticMatrixChart ξ φ Ψ') := by
    obtain ⟨P₀, D₀, B₀', pn, dn, analyticφ, atRoot, chart⟩ := chartData
    refine ⟨⟨P₀, D₀, B₀', pn, dn, analyticφ, atRoot, ?_⟩⟩
    exact germs.mono fun z equal => equal.symm.trans (chart z)
  obtain ⟨chart'⟩ := represented
  have scalarGauge : G'.map (embed.comp F'.subtype) = G.map embed := by
    change (G'.map F'.subtype).map embed = _
    rw [mapG]
  let N' (z : I → ℂ) := G.map embed * rayMonomialMatrix w d (Ψ' z) (weightΨ z)
  have readN : N = N' := by funext z; dsimp only [N, N']; rw [scalarGauge]
  have centeredNormal : N' ξ =
      rayMonomialMatrix w d (rayAnalyticBlockMatrix q R A (rayBlockOrbitPoint q α 0) s)
        (rayAnalyticBlockMatrix_weight q R A (rayBlockOrbitPoint q α 0) s) := by
    rw [← readN]
    refine norm'.trans ?_
    have atPoint := rayAnalyticBlockMatrix_atOrbit q hq α disc R A
      (fun i => (sys i).allowed) B r sums numeric 0 s
    have eq : rayEvaluatedBlockTrajectory M s =
        rayAnalyticBlockMatrix q R A (rayBlockOrbitPoint q α 0) s := atPoint.symm
    congr
  have vanish' : ∀ᶠ z in 𝓝 ξ, rayAuxiliaryForm (embed ∘ τ) (N' z) (rayAnalyticBlockMonomials x z d) = 0 :=
    readN ▸ vanish
  exact rayActualAlgebraicPullback q hq x R A (fun i => (sys i).invertible)
    (fun i => (sys i).absolutelyConvergent) (fun i => (sys i).allowed) (fun i => (sys i).seriesEquation)
    α disc s d separates B r sums numeric φ Ψ' weightΨ G τ chart' centeredNormal vanish'

end ArticleI.Manuscript
