import RayHolomorphicLocalization
import RayActualAuxiliaryComparison
import RayAuxiliaryFirstCoefficient

/-! Translating the coefficient homomorphism in a normalized germ
identity gives the ordinary evaluation at the translated complex
point. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false

theorem rayShiftedPolynomial_eval {I : Type} (q d : I → ℕ) (x : I → ℂ)
    (P : MvPolynomial I K) :
    eval₂ embed x (rayAdvancePolynomial q d P) =
      eval₂ embed (fun i => x i ^ (q i ^ d i)) P := by
  have eq : (eval₂Hom embed x).comp (rayAdvancePolynomial q d) =
      eval₂Hom embed (fun i => x i ^ (q i ^ d i)) := by
    apply MvPolynomial.ringHom_ext <;> simp [rayAdvancePolynomial, RingHom.comp_apply]
  exact DFunLike.congr_fun eq P

theorem rayOrbitBranchAnalytic_polynomial {I : Type} [Fintype I]
    (q s d : I → ℕ) (α : K) (φ : (I → ℂ) → ℂ) (P : MvPolynomial I K) :
    let x₀ := rayBlockOrbitPoint q α s
    let coeff := (rayBranchAnalytic x₀ φ).comp (rayOrbitBranchLocalization q α s)
    coeff (rayAdvanceRegular q d α (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P)) =
      Germ.ofFun (l := 𝓝 x₀) (fun x => eval₂ embed (fun i => x i^(q i^d i)) P) := by
  let x₀ := rayBlockOrbitPoint q α s
  let L := RayBranchLocalization x₀
  let P' := rayAdvancePolynomial q d P
  rw [rayAdvanceRegular_polynomial]
  have base : rayOrbitBranchLocalization q α s (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P') =
      algebraMap (RayBranchPolynomials I) L (Polynomial.C P') := by
    unfold rayOrbitBranchLocalization
    exact IsLocalization.map_eq _ P'
  change rayBranchAnalytic x₀ φ
    (rayOrbitBranchLocalization q α s (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P')) = _
  rw [base]
  unfold rayBranchAnalytic
  rw [IsLocalization.lift_eq]
  apply congrArg Germ.ofFun
  funext x
  exact (Polynomial.eval₂_C _ _).trans (rayShiftedPolynomial_eval q d x P)

private noncomputable def rayGermFamily {X A : Type} [CommRing A] (l : Filter X)
    (f : X → A →+* ℂ) : A →+* Germ l ℂ :=
  (Germ.coeRingHom l).comp
    { toFun := fun a x => f x a
      map_zero' := by funext x; simp
      map_one' := by funext x; simp
      map_add' := by intro a b; funext x; exact map_add (f x) a b
      map_mul' := by intro a b; funext x; exact map_mul (f x) a b }

/-- A zero in the transported polynomial evaluation is the germ
of the pointwise zero of that same polynomial. -/
theorem rayOrbitBranchAnalytic_bidegreeZero {I Y : Type} [Fintype I]
    (q s d : I → ℕ) (α : K) (φ : (I → ℂ) → ℂ)
    (P : MvPolynomial Y (MvPolynomial I K)) (V : (I → ℂ) → Y → ℂ) :
    let x₀ := rayBlockOrbitPoint q α s
    let coeff := (rayBranchAnalytic x₀ φ).comp (rayOrbitBranchLocalization q α s)
    eval₂Hom ((coeff.comp (rayAdvanceRegular q d α)).comp
      (algebraMap (MvPolynomial I K) (RayOrbitRing q α)))
      (fun j => Germ.ofFun (l := 𝓝 x₀) (fun x => V x j)) P = 0 →
    ∀ᶠ x in 𝓝 x₀,
      eval₂Hom (eval₂Hom embed (fun i => x i^(q i^d i))) (V x) P = 0 := by
  let x₀ := rayBlockOrbitPoint q α s
  let coeff := (rayBranchAnalytic x₀ φ).comp (rayOrbitBranchLocalization q α s)
  let f (x : I → ℂ) : MvPolynomial Y (MvPolynomial I K) →+* ℂ := eval₂Hom (eval₂Hom embed (fun i => x i^(q i^d i))) (V x)
  dsimp only
  intro vanish
  have compare :
      eval₂Hom ((coeff.comp (rayAdvanceRegular q d α)).comp
        (algebraMap (MvPolynomial I K) (RayOrbitRing q α)))
        (fun j => Germ.ofFun (l := 𝓝 x₀) (fun x => V x j)) = rayGermFamily (A := MvPolynomial Y (MvPolynomial I K)) (𝓝 x₀) f := by
    apply MvPolynomial.ringHom_ext
    · intro R
      change _ = Germ.ofFun (fun x => f x (C R))
      simp only [f, eval₂Hom_C]
      exact rayOrbitBranchAnalytic_polynomial q s d α φ R
    · intro j
      change _ = Germ.ofFun (fun x => f x (X j))
      simp only [f, eval₂Hom_X']
  change eval₂Hom ((coeff.comp (rayAdvanceRegular q d α)).comp
    (algebraMap (MvPolynomial I K) (RayOrbitRing q α)))
    (fun j => Germ.ofFun (l := 𝓝 x₀) (fun x => V x j)) P = 0 at vanish
  rw [compare] at vanish
  exact Germ.coe_eq.mp vanish

/-- Vanishing of the transported Taylor truncation gives the
factored evaluation of the same remainder on the germ. -/
theorem rayAuxiliaryRemainder_factoredGerm {X Z J : Type}
    [Fintype Z] [DecidableEq Z] [Fintype J] (l : Filter X)
    (τ : J → K) (g : J → MvPowerSeries Z K) (z : X → Z → ℂ) (Y : X → J × J → ℂ)
    (v : X → J → ℂ) {d : ℕ} (p : ℕ)
    (P : Fin (d+1) → MvPolynomial (J × J) (MvPolynomial Z K)) (j : Fin (d+1))
    (least : ∀ i, i < j → P i = 0)
    (values : ∀ᶠ x in l, ∀ j, Summable (fun a => ‖rayMvTerm embed (z x) (g j) a‖) ∧
      HasSum (rayMvTerm embed (z x) (g j)) (v x j)) :
    let F := rayFormalAuxiliaryForm τ g
    let T := rayAuxiliaryTruncate p F (fun i => rayAuxiliaryPolynomialSeries (P i))
    let S := (∑ i, rayAuxiliaryPolynomialSeries (P i) * F^(i : ℕ)) -
      (T : MvPowerSeries Z (MvPolynomial (J × J) K))
    let U (x : X) := ∑ ij : J × J, (Y x ij * embed (τ ij.1)) * v x ij.2
    let E (x : X) :=
      ∑ i : Fin (d+1), eval₂ (eval₂Hom embed (Y x)) (z x) (commAlgEquiv K (J × J) Z (P i)) *
        (U x)^(i.val-j.val)
    (∀ᶠ x in l, eval₂ (eval₂Hom embed (Y x)) (z x) T = 0) →
    ∀ᶠ x in l, HasSum (rayMvTerm (eval₂Hom embed (Y x)) (z x) S) ((U x)^j.val * E x) := by
  dsimp only
  intro truncation
  filter_upwards [values, truncation] with x vals zero
  let f := eval₂Hom (eval₂Hom embed (Y x)) (z x)
  let A (i : Fin (d+1)) := f (commAlgEquiv K (J × J) Z (P i))
  have vanish (i : Fin (d+1)) (h : i < j) : A i = 0 := by
    simp [A, least i h]
  have sum := (rayAuxiliaryRemainder_value τ g (z x) (Y x) (v x) vals p P).2
  rw [zero, sub_zero] at sum
  have factor := rayAuxiliary_removeFirstPower A
    (∑ ij : J × J, (Y x ij * embed (τ ij.1)) * v x ij.2) j vanish
  change HasSum _ (_ * ∑ i, A i * _)
  rw [factor]
  exact sum

end ArticleI.Manuscript
