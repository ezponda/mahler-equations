import RayAlgebraicGermAlgebra
import RayAlgebraicGermAdvance

/-! A common polynomial chart gives algebraic analytic coefficient
germs at the original point, with the denominator inverted only
when its value there is nonzero. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false

theorem rayAlgebraicAnalyticRing_unit {I : Type} [Fintype I] (ξ : I → ℂ)
    (u : rayAlgebraicAnalyticRing ξ) (nonzero : rayAnalyticGermAtPoint ξ u.val ≠ 0) : IsUnit u := by
  obtain ⟨f, analytic, represented⟩ := u.val.property
  have xn : f ξ ≠ 0 := by
    change rayGermAtPoint ξ (u.val : Germ (𝓝 ξ) ℂ) ≠ 0 at nonzero
    rw [← represented] at nonzero
    exact nonzero
  let v := rayAnalyticGermOf ξ (fun z => (f z)⁻¹) (analytic.inv xn)
  have fmem : rayAnalyticGermOf ξ f analytic ∈ rayAlgebraicAnalyticRing ξ := by
    have eq : rayAnalyticGermOf ξ f analytic = u.val := Subtype.ext represented
    rw [eq]
    exact u.property
  let V : rayAlgebraicAnalyticRing ξ := ⟨v, rayAlgebraicAnalyticRing_inv ξ f analytic xn fmem⟩
  apply IsUnit.of_mul_eq_one V
  apply Subtype.ext
  apply Subtype.ext
  change (u.val : Germ (𝓝 ξ) ℂ) * Germ.ofFun (fun z => (f z)⁻¹) = Germ.ofFun (1 : (I → ℂ) → ℂ)
  rw [← represented, ← Germ.coe_mul, Germ.coe_eq]
  exact ((analytic.continuousAt).eventually_ne xn).mono fun z hz => mul_inv_cancel₀ hz

private noncomputable def rayChartPolynomialCoefficients {I : Type} [Fintype I]
    (q d : I → ℕ) (ξ : I → ℂ) :
    MvPolynomial I K →+* rayAlgebraicAnalyticRing ξ :=
  (rayGermPolynomialRingHom ξ).codRestrict (rayAlgebraicAnalyticRing ξ)
    (rayGermPolynomialRingHom_algebraic ξ) |>.comp (rayAdvancePolynomial q d)

private noncomputable def rayChartGerm {I : Type} [Fintype I] (ξ : I → ℂ) :
    rayAlgebraicAnalyticRing ξ →+* Germ (𝓝 ξ) ℂ :=
  (rayAnalyticGermRing ξ).subtype.comp (rayAlgebraicAnalyticRing ξ).subtype

theorem rayAlgebraicChartEntry {I : Type} [Fintype I]
    (q d : I → ℕ) (hq : ∀ i, 0 < q i) (ξ : I → ℂ) (P : Polynomial (MvPolynomial I K))
    (nonzero : P ≠ 0) (φ : (I → ℂ) → ℂ)
    (analytic : AnalyticAt ℂ φ (rayCoordinateAdvance q d ξ))
    (root : ∀ᶠ z in 𝓝 (rayCoordinateAdvance q d ξ),
      Polynomial.eval₂RingHom (eval₂Hom embed z) (φ z) P = 0)
    (D : MvPolynomial I K) (unit : eval₂ embed (rayCoordinateAdvance q d ξ) D ≠ 0)
    (N : Polynomial (MvPolynomial I K)) :
    ∃ g : rayAlgebraicAnalyticRing ξ,
      rayChartGerm ξ g =
        Germ.ofFun (fun z => (eval₂ embed (rayCoordinateAdvance q d z) D)⁻¹ *
          Polynomial.eval₂RingHom (eval₂Hom embed (rayCoordinateAdvance q d z))
            (φ (rayCoordinateAdvance q d z)) N) := by
  let F (z : I → ℂ) := φ (rayCoordinateAdvance q d z)
  have analyticF : AnalyticAt ℂ F ξ := analytic.comp (rayCoordinateAdvance_analyticAt q d ξ)
  let p : rayAlgebraicAnalyticRing ξ :=
    ⟨rayAnalyticGermOf ξ F analyticF,
      (rayAlgebraicAnalyticRing_mem ξ _).2 (rayAnalyticRoot_afterAdvance q d hq ξ P nonzero φ analytic root)⟩
  let j := rayChartPolynomialCoefficients q d ξ
  let e := rayChartGerm ξ
  let ev (z : I → ℂ) := eval₂Hom embed (rayCoordinateAdvance q d z)
  have scalar (Q : MvPolynomial I K) : e (j Q) = Germ.ofFun (fun z => ev z Q) := by
    change Germ.ofFun (fun z => eval₂ embed z (rayAdvancePolynomial q d Q)) = _
    apply congrArg Germ.ofFun
    funext z
    exact rayShiftedPolynomial_eval q d z Q
  have hn : rayAnalyticGermAtPoint ξ (j D).val ≠ 0 := by
    change rayGermAtPoint ξ (e (j D)) ≠ 0
    rw [scalar]
    exact unit
  obtain ⟨den, hd⟩ := rayAlgebraicAnalyticRing_unit ξ (j D) hn
  let inv : rayAlgebraicAnalyticRing ξ := ↑(den⁻¹ : (rayAlgebraicAnalyticRing ξ)ˣ)
  let eN := Polynomial.eval₂RingHom j p
  let n (z : I → ℂ) := Polynomial.eval₂RingHom (ev z) (F z) N
  let poly : Polynomial (MvPolynomial I K) →+* Germ (𝓝 ξ) ℂ :=
    (Germ.coeRingHom (𝓝 ξ)).comp
      { toFun := fun Q z => Polynomial.eval₂RingHom (ev z) (F z) Q
        map_zero' := by funext z; simp
        map_one' := by funext z; simp
        map_add' := by intro P Q; funext z; exact map_add (Polynomial.eval₂RingHom _ _) P Q
        map_mul' := by intro P Q; funext z; exact map_mul (Polynomial.eval₂RingHom _ _) P Q }
  have same : e.comp eN = poly := by
    apply Polynomial.ringHom_ext
    · intro Q
      change e (Polynomial.eval₂ j p (Polynomial.C Q)) =
        Germ.ofFun (fun z => Polynomial.eval₂ (ev z) (F z) (Polynomial.C Q))
      rw [Polynomial.eval₂_C, scalar]
      exact congrArg Germ.ofFun (funext fun z => (Polynomial.eval₂_C _ _).symm)
    · change e (Polynomial.eval₂ j p Polynomial.X) =
        Germ.ofFun (fun z => Polynomial.eval₂ (ev z) (F z) Polynomial.X)
      rw [Polynomial.eval₂_X]
      exact congrArg Germ.ofFun (funext fun z => (Polynomial.eval₂_X _ _).symm)
  have denProduct : e (j D) * e inv = 1 := by
    rw [← map_mul, ← hd]
    exact (congrArg e den.val_inv).trans (map_one _)
  have unitGerm : IsUnit (e (j D)) := IsUnit.of_mul_eq_one _ denProduct
  have analyticD : AnalyticAt ℂ (fun z => ev z D) ξ :=
    (rayPolynomialAnalyticAt D (rayCoordinateAdvance q d ξ)).comp
      (f := rayCoordinateAdvance q d) (x := ξ) (rayCoordinateAdvance_analyticAt q d ξ)
  have invRead : e inv = Germ.ofFun (fun z => (ev z D)⁻¹) := by
    have eq : e (j D) * Germ.ofFun (fun z => (ev z D)⁻¹) = 1 := by
      rw [scalar, ← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
      exact (analyticD.continuousAt.eventually_ne unit).mono fun z hz => mul_inv_cancel₀ hz
    exact unitGerm.mul_left_cancel (denProduct.trans eq.symm)
  refine ⟨inv * eN N, ?_⟩
  change e (inv * eN N) = _
  rw [map_mul, invRead, show e (eN N) = Germ.ofFun n from DFunLike.congr_fun same N, ← Germ.coe_mul]
  rfl

end ArticleI.Manuscript
