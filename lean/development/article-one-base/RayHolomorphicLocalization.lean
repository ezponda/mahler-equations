import RayHolomorphicIdentities
import ReciprocalRayRelation
import RayAnalyticRealization

/-! Algebraic identities on the matrix entries survive as local
holomorphic identities after evaluating the primitive branch.
The coefficient localization uses only denominators regular at
the chosen anchor. -/
namespace ArticleI.Manuscript
open Polynomial Filter
open scoped Topology

set_option autoImplicit false

abbrev RayBranchPolynomials (I : Type) := Polynomial (MvPolynomial I K)

private noncomputable def rayBranchGerm {I : Type} [Fintype I] (x₀ : I → ℂ) (φ : (I → ℂ) → ℂ) :
    RayBranchPolynomials I →+* Germ (𝓝 x₀) ℂ :=
  (Germ.coeRingHom (𝓝 x₀)).comp
    { toFun := fun P x => Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom embed x) (φ x) P
      map_zero' := by funext x; simp
      map_one' := by funext x; simp
      map_add' := by intro P Q; funext x; exact map_add (Polynomial.eval₂RingHom _ _) P Q
      map_mul' := by intro P Q; funext x; exact map_mul (Polynomial.eval₂RingHom _ _) P Q }

noncomputable def rayBranchBaseHom (I : Type) :
    MvPolynomial I K →+* AlgebraicClosure (FractionRing (MvPolynomial I K)) :=
  (algebraMap (FractionRing (MvPolynomial I K)) (AlgebraicClosure (FractionRing (MvPolynomial I K)))).comp
    (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)))

private theorem rayBranchBaseHom_injective (I : Type) : Function.Injective (rayBranchBaseHom I) :=
  (algebraMap (FractionRing (MvPolynomial I K)) (AlgebraicClosure (FractionRing (MvPolynomial I K)))).injective.comp
    (IsFractionRing.injective _ _)

/-- The coefficients inverted at the anchor are exactly the
polynomials nonzero there, viewed as constants in the primitive
variable. -/
noncomputable def rayBranchDenominators {I : Type} (x₀ : I → ℂ) : Submonoid (RayBranchPolynomials I) :=
  (orbitDenominators embed (fun _ : Unit => x₀)).map Polynomial.C

abbrev RayBranchLocalization {I : Type} (x₀ : I → ℂ) :=
  Localization (rayBranchDenominators x₀)

noncomputable def rayBranchAlgebraic {I : Type} (x₀ : I → ℂ)
    (π : AlgebraicClosure (FractionRing (MvPolynomial I K))) :
    RayBranchLocalization x₀ →+* AlgebraicClosure (FractionRing (MvPolynomial I K)) :=
  IsLocalization.lift (M := rayBranchDenominators x₀) (S := RayBranchLocalization x₀)
    (g := Polynomial.eval₂RingHom (rayBranchBaseHom I) π) fun D => by
      obtain ⟨Q, hQ, eq⟩ := D.property
      rw [← eq]
      change IsUnit (Polynomial.eval₂ (rayBranchBaseHom I) π (C Q))
      rw [Polynomial.eval₂_C]
      exact isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff _ (rayBranchBaseHom_injective I)).mpr (fun z => hQ () (by rw [z]; simp)))

noncomputable def rayBranchAnalytic {I : Type} [Fintype I] (x₀ : I → ℂ) (φ : (I → ℂ) → ℂ) :
    RayBranchLocalization x₀ →+* Germ (𝓝 x₀) ℂ :=
  IsLocalization.lift (M := rayBranchDenominators x₀) (S := RayBranchLocalization x₀) (g := rayBranchGerm x₀ φ) fun D => by
    obtain ⟨Q, hQ, eq⟩ := D.property
    rw [← eq]
    let v (x : I → ℂ) := MvPolynomial.eval₂ embed x Q
    have read : rayBranchGerm x₀ φ (Polynomial.C Q) = Germ.ofFun v := by
      apply congrArg Germ.ofFun
      funext x
      exact Polynomial.eval₂_C _ _
    rw [read]
    have analytic : AnalyticAt ℂ v x₀ := by
      have param : AnalyticAt ℂ (fun x : I → ℂ => (x,(0 : ℂ))) x₀ := analyticAt_id.prod analyticAt_const
      exact (rayOrbitPolynomial_graph_analytic Q (x₀,0)).comp
        (f := fun x : I → ℂ => (x,(0 : ℂ))) (x := x₀) param
    have nonzero : ∀ᶠ x in 𝓝 x₀, v x ≠ 0 :=
      analytic.continuousAt.tendsto.eventually (eventually_ne_nhds (hQ ()))
    apply IsUnit.of_mul_eq_one (Germ.ofFun fun x => (v x)⁻¹)
    change (↑v : Germ (𝓝 x₀) ℂ) * (↑(fun x => (v x)⁻¹) : Germ (𝓝 x₀) ℂ) = 1
    rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
    exact nonzero.mono fun _ hx => mul_inv_cancel₀ hx

/-- Zero identities in the algebraic realization give zero identities
in the germs of the holomorphic branch, with every denominator
regular at the anchor already inverted. -/
theorem rayBranchLocalization_transport {I : Type} [Fintype I]
    (x₀ : I → ℂ) (π : AlgebraicClosure (FractionRing (MvPolynomial I K))) (φ : (I → ℂ) → ℂ)
    (analytic : AnalyticAt ℂ φ x₀) (P : RayBranchPolynomials I)
    (a : MvPolynomial I K) (ha : a ≠ 0)
    (clear : P.map (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K))) =
      C (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) a) *
        minpoly (FractionRing (MvPolynomial I K)) π)
    (branch : ∀ᶠ x in 𝓝 x₀, (P.map (MvPolynomial.eval₂Hom embed x)).eval (φ x) = 0)
    (v : RayBranchLocalization x₀) (relation : rayBranchAlgebraic x₀ π v = 0) :
    rayBranchAnalytic x₀ φ v = 0 := by
  let L := RayBranchLocalization x₀
  let F := FractionRing (MvPolynomial I K)
  obtain ⟨G, D, frac⟩ := IsLocalization.exists_mk'_eq (rayBranchDenominators x₀) v
  have product : v * algebraMap (RayBranchPolynomials I) L D = algebraMap (RayBranchPolynomials I) L G := by
    rw [← frac]
    exact IsLocalization.mk'_spec _ G D
  have Ωzero := congrArg (rayBranchAlgebraic x₀ π) product
  rw [map_mul, relation, zero_mul] at Ωzero
  have readOld : rayBranchAlgebraic x₀ π (algebraMap (RayBranchPolynomials I) L G) =
      Polynomial.eval₂RingHom (rayBranchBaseHom I) π G := by
    unfold rayBranchAlgebraic
    exact IsLocalization.lift_eq (M := rayBranchDenominators x₀) (S := L) _ G
  have old : Polynomial.eval₂RingHom (rayBranchBaseHom I) π G = 0 :=
    readOld.symm.trans Ωzero.symm
  have old' : aeval π (G.map (algebraMap (MvPolynomial I K) F)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact old
  have zero := rayPrimitiveBranch_preserves_polynomial_id π P G a ha clear old' x₀ φ analytic branch
  have germ : rayBranchGerm x₀ φ G = 0 := by
    change (↑(fun x => Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom embed x) (φ x) G) :
      Germ (𝓝 x₀) ℂ) = ↑(0 : (I → ℂ) → ℂ)
    rw [Germ.coe_eq]
    exact zero.mono fun x hx => (Polynomial.eval_map (f := MvPolynomial.eval₂Hom embed x) (p := G) (φ x)).symm.trans hx
  have read := congrArg (rayBranchAnalytic x₀ φ) product
  rw [map_mul] at read
  have readGerm : rayBranchAnalytic x₀ φ (algebraMap (RayBranchPolynomials I) L G) =
      rayBranchGerm x₀ φ G := by
    unfold rayBranchAnalytic
    exact IsLocalization.lift_eq (M := rayBranchDenominators x₀) (S := L) _ G
  have right := readGerm.trans germ
  have unit := (IsLocalization.map_units L D).map (rayBranchAnalytic x₀ φ)
  exact unit.mul_right_cancel (read.trans (right.trans (zero_mul _).symm))

/-- Polynomial relations of entries represented in the branch
localization become relations of their holomorphic germs. -/
theorem rayBranchLocalization_matrix_transport {I U A : Type} [Fintype I] [CommRing A]
    (x₀ : I → ℂ) (π : AlgebraicClosure (FractionRing (MvPolynomial I K))) (φ : (I → ℂ) → ℂ)
    (analytic : AnalyticAt ℂ φ x₀) (P : RayBranchPolynomials I)
    (a : MvPolynomial I K) (ha : a ≠ 0)
    (clear : P.map (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K))) =
      C (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) a) *
        minpoly (FractionRing (MvPolynomial I K)) π)
    (branch : ∀ᶠ x in 𝓝 x₀, (P.map (MvPolynomial.eval₂Hom embed x)).eval (φ x) = 0)
    (aCoeff : A →+* RayBranchLocalization x₀)
    (x : U → RayBranchLocalization x₀) (Q : MvPolynomial U A)
    (identity : MvPolynomial.eval₂Hom ((rayBranchAlgebraic x₀ π).comp aCoeff)
      (fun i => rayBranchAlgebraic x₀ π (x i)) Q = 0) :
    MvPolynomial.eval₂Hom ((rayBranchAnalytic x₀ φ).comp aCoeff)
      (fun i => rayBranchAnalytic x₀ φ (x i)) Q = 0 := by
  rw [← MvPolynomial.map_eval₂Hom aCoeff x (rayBranchAlgebraic x₀ π) Q] at identity
  rw [← MvPolynomial.map_eval₂Hom aCoeff x (rayBranchAnalytic x₀ φ) Q]
  exact rayBranchLocalization_transport x₀ π φ analytic P a ha clear branch _ identity

/-- Coefficients regular on the full product orbit are regular at the
chosen point of that orbit. This map can supply the coefficients of
a transported relation to the branch-local identity theorem. -/
noncomputable def rayOrbitBranchLocalization {I : Type} (q : I → ℕ) (α : K) (s : I → ℕ) :
    RayOrbitRing q α →+* RayBranchLocalization (rayBlockOrbitPoint q α s) :=
  IsLocalization.map (M := orbitDenominators embed (rayBlockOrbitPoint q α))
    (T := rayBranchDenominators (rayBlockOrbitPoint q α s))
    (RayBranchLocalization (rayBlockOrbitPoint q α s)) Polynomial.C fun Q h =>
      ⟨Q, fun _ => h s, rfl⟩

/-- Each represented matrix entry maps both to its original algebraic
value and to the germ of the quotient on the chosen analytic branch. -/
theorem rayBranchLocalization_entry {I J : Type} [Fintype I]
    (x₀ : I → ℂ) (π : AlgebraicClosure (FractionRing (MvPolynomial I K)))
    (φ : (I → ℂ) → ℂ) (D : MvPolynomial I K) (dNZ : MvPolynomial.eval₂ embed x₀ D ≠ 0)
    (B : Matrix J J (RayBranchPolynomials I)) (C : Matrix J J (AlgebraicClosure (FractionRing (MvPolynomial I K))))
    (rep : B.map (Polynomial.eval₂RingHom (rayBranchBaseHom I) π) = rayBranchBaseHom I D • C) :
    ∃ (V : Matrix J J (RayBranchLocalization x₀)),
      V.map (rayBranchAlgebraic x₀ π) = C ∧
        ∀ i j, rayBranchAnalytic x₀ φ (V i j) =
          Germ.ofFun (fun x => (MvPolynomial.eval₂ embed x D)⁻¹ *
            (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom embed x) (φ x)) (B i j)) := by
  let L := RayBranchLocalization x₀
  let den : rayBranchDenominators x₀ := ⟨Polynomial.C D, ⟨D, fun _ => dNZ, rfl⟩⟩
  let V : Matrix J J L := fun i j => IsLocalization.mk' L (B i j) den
  refine ⟨V, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    change rayBranchAlgebraic x₀ π (IsLocalization.mk' L (B i j) den) = C i j
    unfold rayBranchAlgebraic
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    change (Polynomial.eval₂RingHom (rayBranchBaseHom I) π) (B i j) =
      Polynomial.eval₂ (rayBranchBaseHom I) π (Polynomial.C D) * C i j
    rw [Polynomial.eval₂_C]
    exact congrFun (congrFun rep i) j
  · intro i j
    change rayBranchAnalytic x₀ φ (IsLocalization.mk' L (B i j) den) =
      Germ.ofFun (fun x => (MvPolynomial.eval₂ embed x D)⁻¹ *
        (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom embed x) (φ x)) (B i j))
    unfold rayBranchAnalytic
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    have readDen : rayBranchGerm x₀ φ (Polynomial.C D) =
        Germ.ofFun (fun x => MvPolynomial.eval₂ embed x D) := by
      apply congrArg Germ.ofFun
      funext x
      exact Polynomial.eval₂_C _ _
    change (↑(fun x => (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom embed x) (φ x)) (B i j)) :
        Germ (𝓝 x₀) ℂ) = rayBranchGerm x₀ φ (Polynomial.C D) * _
    rw [readDen]
    rw [← Germ.coe_mul, Germ.coe_eq]
    have analytic : AnalyticAt ℂ (fun x => MvPolynomial.eval₂ embed x D) x₀ := by
      have param : AnalyticAt ℂ (fun x : I → ℂ => (x,(0 : ℂ))) x₀ := analyticAt_id.prod analyticAt_const
      exact (rayOrbitPolynomial_graph_analytic D (x₀,0)).comp (f := fun x : I → ℂ => (x,(0 : ℂ))) (x := x₀) param
    filter_upwards [analytic.continuousAt.tendsto.eventually (eventually_ne_nhds dNZ)] with t ht
    change (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom embed t) (φ t)) (B i j) =
      MvPolynomial.eval₂ embed t D * ((MvPolynomial.eval₂ embed t D)⁻¹ *
        (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom embed t) (φ t)) (B i j))
    rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]

/-- The embedding of orbit-regular coefficients into the algebraic
function field agrees with the branch localization map. -/
theorem rayOrbitBranchLocalization_algebraic {I : Type} (q : I → ℕ) (α : K) (s : I → ℕ)
    (π : AlgebraicClosure (FractionRing (MvPolynomial I K))) :
    (rayBranchAlgebraic (rayBlockOrbitPoint q α s) π).comp (rayOrbitBranchLocalization q α s) =
      (algebraMap (FractionRing (MvPolynomial I K))
        (AlgebraicClosure (FractionRing (MvPolynomial I K)))).comp (rayOrbitToFraction q α) := by
  apply IsLocalization.ringHom_ext (orbitDenominators embed (rayBlockOrbitPoint q α))
  apply RingHom.ext
  intro Q
  have move : rayOrbitBranchLocalization q α s (algebraMap (MvPolynomial I K) (RayOrbitRing q α) Q) =
      algebraMap (RayBranchPolynomials I) (RayBranchLocalization (rayBlockOrbitPoint q α s)) (Polynomial.C Q) := by
    unfold rayOrbitBranchLocalization
    exact IsLocalization.map_eq _ Q
  have fraction : rayOrbitToFraction q α (algebraMap (MvPolynomial I K) (RayOrbitRing q α) Q) =
      algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) Q := by
    unfold rayOrbitToFraction
    exact IsLocalization.map_eq _ Q
  simp only [RingHom.comp_apply, move, fraction]
  unfold rayBranchAlgebraic
  have read : Polynomial.eval₂RingHom (rayBranchBaseHom I) π (C Q) = rayBranchBaseHom I Q :=
    Polynomial.eval₂_C _ _
  exact (IsLocalization.lift_eq _ (C Q)).trans read

set_option maxHeartbeats 1400000 in
/-- The transported relation of the algebraic matrix and a regular
cocycle factor holds in the holomorphic germs at the selected point,
with the same denominator and the same coefficient substitution. -/
theorem rayAnalyticMatrix_transport {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (q s d : I → ℕ) (α : K)
    (π : AlgebraicClosure (FractionRing (MvPolynomial I K))) (φ : (I → ℂ) → ℂ)
    (analytic : AnalyticAt ℂ φ (rayBlockOrbitPoint q α s))
    (P : RayBranchPolynomials I) (a D : MvPolynomial I K) (ha : a ≠ 0)
    (dn : MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) D ≠ 0)
    (clear : P.map (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K))) =
      C (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) a) *
        minpoly (FractionRing (MvPolynomial I K)) π)
    (branch : ∀ᶠ x in 𝓝 (rayBlockOrbitPoint q α s), (P.map (MvPolynomial.eval₂Hom embed x)).eval (φ x) = 0)
    (B : Matrix J J (RayBranchPolynomials I)) (C : Matrix J J (AlgebraicClosure (FractionRing (MvPolynomial I K))))
    (representation : B.map (Polynomial.eval₂RingHom (rayBranchBaseHom I) π) = rayBranchBaseHom I D • C)
    (T : Matrix J J (RayOrbitRing q α)) (Q : MvPolynomial (J × J) (RayOrbitRing q α)) :
    let F := FractionRing (MvPolynomial I K)
    let e := (algebraMap F (AlgebraicClosure F)).comp (rayOrbitToFraction q α)
    let x₀ := rayBlockOrbitPoint q α s
    let coeff := (rayBranchAnalytic x₀ φ).comp (rayOrbitBranchLocalization q α s)
    let Ψ (x : I → ℂ) : Matrix J J ℂ :=
      (MvPolynomial.eval₂ embed x D)⁻¹ • B.map (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom embed x) (φ x))
    let germΨ : Matrix J J (Germ (𝓝 x₀) ℂ) := fun i j => Germ.ofFun (fun x => Ψ x i j)
    MvPolynomial.eval₂Hom (e.comp (rayAdvanceRegular q d α)) (fun ij => (C * T.map e) ij.1 ij.2) Q = 0 →
    MvPolynomial.eval₂Hom (coeff.comp (rayAdvanceRegular q d α))
      (fun ij => (germΨ * T.map coeff) ij.1 ij.2) Q = 0 := by
  let F := FractionRing (MvPolynomial I K)
  let e := (algebraMap F (AlgebraicClosure F)).comp (rayOrbitToFraction q α)
  let x₀ := rayBlockOrbitPoint q α s
  let pull := rayOrbitBranchLocalization q α s
  let coeff := (rayBranchAnalytic x₀ φ).comp pull
  let Vₐ := rayBranchAlgebraic x₀ π
  let Vg := rayBranchAnalytic x₀ φ
  let Ψ (x : I → ℂ) : Matrix J J ℂ :=
    (MvPolynomial.eval₂ embed x D)⁻¹ • B.map (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom embed x) (φ x))
  let germΨ : Matrix J J (Germ (𝓝 x₀) ℂ) := fun i j => Germ.ofFun (fun x => Ψ x i j)
  dsimp only
  intro identity
  obtain ⟨V, algebraic, germ⟩ := rayBranchLocalization_entry x₀ π φ D dn B C representation
  have coefficients : Vₐ.comp pull = e := rayOrbitBranchLocalization_algebraic q α s π
  have alg : (V * T.map pull).map Vₐ = C * T.map e := by
    rw [Matrix.map_mul (f := Vₐ), algebraic]
    congr 1
    apply Matrix.ext
    intro i j
    exact DFunLike.congr_fun coefficients _
  have analyticValues : (V * T.map pull).map Vg = germΨ * T.map coeff := by
    rw [Matrix.map_mul (f := Vg)]
    congr 1
    apply Matrix.ext
    intro i j
    exact germ i j
  have id' : MvPolynomial.eval₂Hom (Vₐ.comp (pull.comp (rayAdvanceRegular q d α)))
      (fun ij : J × J => ((V * T.map pull).map Vₐ) ij.1 ij.2) Q = 0 := by
    rw [← RingHom.comp_assoc, coefficients, alg]
    exact identity
  have goal := rayBranchLocalization_matrix_transport x₀ π φ analytic P a ha clear branch
    (pull.comp (rayAdvanceRegular q d α)) (fun ij : J × J => (V * T.map pull) ij.1 ij.2) Q id'
  rw [← RingHom.comp_assoc] at goal
  change MvPolynomial.eval₂Hom (coeff.comp (rayAdvanceRegular q d α))
    (fun ij : J × J => ((V * T.map pull).map Vg) ij.1 ij.2) Q = 0 at goal
  rw [analyticValues] at goal
  exact goal

set_option maxHeartbeats 1500000 in
/-- One anchor works simultaneously for the analytic matrix and all
its transported regular relations at subsequent times in the chosen
piecewise syndetic class. -/
theorem reciprocalRay_transport_at_analyticRealization (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ) (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℕ) (hb : 2 ≤ b) {W : Set ℕ} (many : RayPiecewiseSyndetic W)
    (C : Matrix (Sigma U) (Sigma U) (AlgebraicClosure (FractionRing (MvPolynomial I K))))
    (cn : C.det ≠ 0)
    (L : Ideal (MvPolynomial (Sigma U × Sigma U) (RayOrbitRing q (1 / (b : K)))))
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q (1 / (b : K))))
    (transport :
      let F := FractionRing (MvPolynomial I K)
      let e := (algebraMap F (AlgebraicClosure F)).comp (rayOrbitToFraction q (1 / (b : K)))
      ∀ t ∈ W, ∀ u ∈ W, t ≤ u →
        let d (i : I) := k i u - k i t
        ∀ Q ∈ L, MvPolynomial.eval₂Hom (e.comp (rayAdvanceRegular q d (1 / (b : K))))
          (fun ij => (C * (rayRegularBlockMatrix M d).map e) ij.1 ij.2) Q = 0)
    (ρ : ℝ) (hp : 0 < ρ) (N : ℕ) :
    let α : K := 1 / (b : K)
    ∃ (t : ℕ) (φ : (I → ℂ) → ℂ)
      (Ψ : (I → ℂ) → Matrix (Sigma U) (Sigma U) ℂ),
      t ∈ W ∧ N ≤ t ∧
      let x₀ := rayBlockOrbitPoint q α (fun i => k i t)
      let coeff := (rayBranchAnalytic x₀ φ).comp (rayOrbitBranchLocalization q α (fun i => k i t))
      let germΨ : Matrix (Sigma U) (Sigma U) (Germ (𝓝 x₀) ℂ) := fun i j => Germ.ofFun (fun x => Ψ x i j)
      (∀ i, ‖x₀ i‖ < ρ) ∧ (∀ i j, AnalyticAt ℂ (fun x => Ψ x i j) x₀) ∧ (Ψ x₀).det ≠ 0 ∧
      ∀ u ∈ W, t ≤ u →
        let d (i : I) := k i u - k i t
        ∀ Q ∈ L, MvPolynomial.eval₂Hom (coeff.comp (rayAdvanceRegular q d α))
          (fun ij => (germΨ * (rayRegularBlockMatrix M d).map coeff) ij.1 ij.2) Q = 0 := by
  let α : K := 1 / (b : K)
  obtain ⟨π, P, a, D, B, an, _, clear, rep, t, y, φ, ht, htN, size, dn, analytic, _, _, branch,
    entries, determinant⟩ :=
    reciprocalRay_analyticMatrixRealization subspace q hq independent k E error b hb many C cn ρ hp N
  let x₀ := rayBlockOrbitPoint q α (fun i => k i t)
  have anchorEq : x₀ = fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t) := by
    funext i
    change embed ((1 / (b : K)) ^ (q i ^ k i t)) = _
    rw [one_div, map_pow, map_inv₀, map_natCast]
  let Ψ (x : I → ℂ) : Matrix (Sigma U) (Sigma U) ℂ :=
    (MvPolynomial.eval₂ embed x D)⁻¹ • B.map (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom embed x) (φ x))
  refine ⟨t, φ, Ψ, ht, htN, ?_, ?_, ?_, ?_⟩
  · change ∀ i, ‖x₀ i‖ < ρ
    rw [anchorEq]
    exact size
  · intro i j
    change AnalyticAt ℂ (fun x => Ψ x i j) x₀
    rw [anchorEq]
    exact entries i j
  · change (Ψ x₀).det ≠ 0
    rw [anchorEq]
    exact determinant
  · intro u hu before
    dsimp only
    intro Q hQ
    have hn : MvPolynomial.eval₂ embed x₀ D ≠ 0 := by rw [anchorEq]; exact dn
    have ana : AnalyticAt ℂ φ x₀ := by rwa [anchorEq]
    have localRoot : ∀ᶠ x in 𝓝 x₀, (P.map (MvPolynomial.eval₂Hom embed x)).eval (φ x) = 0 := by
      rwa [anchorEq]
    exact rayAnalyticMatrix_transport q (fun i => k i t) (fun i => k i u-k i t) α π φ ana P a D an hn
      clear localRoot B C rep _ Q (transport t ht u hu before Q hQ)

end ArticleI.Manuscript
