import ReciprocalRayRelation
import Mathlib.RingTheory.Localization.Integer

/-! Clearing coefficients in the regular orbit ring, extending
coordinate dilation to K(z), and the saturated transport identity. -/
namespace ArticleI.Manuscript
open scoped BigOperators

set_option autoImplicit false

private noncomputable def rayScaledExponent {I : Type} [Fintype I] (q d : I → ℕ) (a : I →₀ ℕ) :=
  Finsupp.equivFunOnFinite.symm (fun i => (q i ^ d i) * a i)

private theorem rayScaledExponent_apply {I : Type} [Fintype I]
    (q d : I → ℕ) (a : I →₀ ℕ) (i : I) :
    rayScaledExponent q d a i = (q i ^ d i) * a i := by
  simp [rayScaledExponent]

private theorem rayScaledExponent_injective {I : Type} [Fintype I] (q d : I → ℕ)
    (hq : ∀ i, 0 < q i) : Function.Injective (rayScaledExponent q d) := by
  intro a b eq
  apply Finsupp.ext
  intro i
  have read := DFunLike.congr_fun eq i
  simp only [rayScaledExponent_apply] at read
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (hq i) _) read

private theorem rayAdvancePolynomial_monomial {I : Type} [Fintype I] (q d : I → ℕ)
    (a : I →₀ ℕ) (c : K) :
    rayAdvancePolynomial q d (MvPolynomial.monomial a c) =
      MvPolynomial.monomial (rayScaledExponent q d a) c := by
  classical
  rw [rayAdvancePolynomial, MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  simp [rayScaledExponent_apply, pow_mul]

private theorem rayAdvancePolynomial_injective {I : Type} [Fintype I]
    (q d : I → ℕ) (hq : ∀ i, 0 < q i) : Function.Injective (rayAdvancePolynomial q d) := by
  classical
  have co (P : MvPolynomial I K) (a : I →₀ ℕ) :
      (rayAdvancePolynomial q d P).coeff (rayScaledExponent q d a) = P.coeff a := by
    induction P using MvPolynomial.induction_on' <;>
      simp [*, rayAdvancePolynomial_monomial, (rayScaledExponent_injective q d hq).eq_iff]
  intro P Q eq
  apply MvPolynomial.ext
  intro a
  rw [← co P a, eq, co]

/-- Every variable is raised to a positive power, so the dilation
extends to the full rational function field. -/
noncomputable def rayAdvanceFraction {I : Type} [Fintype I] (q d : I → ℕ) (hq : ∀ i, 0 < q i) :
    FractionRing (MvPolynomial I K) →+* FractionRing (MvPolynomial I K) :=
  IsLocalization.map (M := nonZeroDivisors (MvPolynomial I K)) (T := nonZeroDivisors (MvPolynomial I K))
    (FractionRing (MvPolynomial I K)) (rayAdvancePolynomial q d) fun _P h =>
      mem_nonZeroDivisors_iff_ne_zero.mpr
        ((map_ne_zero_iff _ (rayAdvancePolynomial_injective q d hq)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp h))

private theorem rayAdvanceFraction_comp {I : Type} [Fintype I]
    (q d : I → ℕ) (hq : ∀ i, 0 < q i) (α : K) :
    (rayAdvanceFraction q d hq).comp (rayOrbitToFraction q α) =
      (rayOrbitToFraction q α).comp (rayAdvanceRegular q d α) := by
  apply IsLocalization.ringHom_ext (orbitDenominators embed (rayBlockOrbitPoint q α))
  apply RingHom.ext
  intro P
  have fraction (Q : MvPolynomial I K) :
      rayAdvanceFraction q d hq (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) Q) =
        algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) (rayAdvancePolynomial q d Q) := by
    unfold rayAdvanceFraction
    exact IsLocalization.map_eq _ Q
  have regular (Q : MvPolynomial I K) :
      rayOrbitToFraction q α (algebraMap (MvPolynomial I K) (RayOrbitRing q α) Q) = algebraMap _ _ Q := by
    unfold rayOrbitToFraction
    exact IsLocalization.map_eq _ Q
  simp only [RingHom.comp_apply, regular, rayAdvanceRegular_polynomial, fraction]

/-- A common denominator gives a polynomial in the everywhere regular
orbit ring. The denominator is taken from the polynomial base ring. -/
theorem rayOrbit_clearFractionCoefficients {I U : Type} (q : I → ℕ) (α : K)
    (P : MvPolynomial U (FractionRing (MvPolynomial I K))) :
    ∃ (D : MvPolynomial I K) (Q : MvPolynomial U (RayOrbitRing q α)), D ≠ 0 ∧
      MvPolynomial.map (rayOrbitToFraction q α) Q = MvPolynomial.C (algebraMap _ _ D) * P := by
  classical
  let F := FractionRing (MvPolynomial I K)
  let S := nonZeroDivisors (MvPolynomial I K)
  let D := IsLocalization.commonDenom S P.support P.coeff
  let Q : MvPolynomial U (RayOrbitRing q α) := ∑ a : P.support,
    MvPolynomial.monomial a.val (algebraMap _ _ (IsLocalization.integerMultiple S P.support P.coeff a))
  have reg (c : MvPolynomial I K) :
      rayOrbitToFraction q α (algebraMap _ _ c) = algebraMap (MvPolynomial I K) F c := by
    unfold rayOrbitToFraction
    exact IsLocalization.map_eq _ c
  refine ⟨D, Q, mem_nonZeroDivisors_iff_ne_zero.mp D.property, ?_⟩
  have coeff (a : P.support) :
      algebraMap (MvPolynomial I K) F (IsLocalization.integerMultiple S P.support P.coeff a) =
        algebraMap (MvPolynomial I K) F (D : MvPolynomial I K) * P.coeff a := by
    have read := IsLocalization.map_integerMultiple S P.support P.coeff a
    change algebraMap (MvPolynomial I K) F (IsLocalization.integerMultiple S P.support P.coeff a) =
      (D : MvPolynomial I K) • P.coeff a at read
    simpa only [Algebra.smul_def] using read
  calc
    MvPolynomial.map (rayOrbitToFraction q α) Q =
        ∑ a : P.support, MvPolynomial.C (algebraMap (MvPolynomial I K) F (D : MvPolynomial I K)) *
          MvPolynomial.monomial a.val (P.coeff a) := by
      simp only [Q, map_sum, MvPolynomial.map_monomial, reg, coeff, MvPolynomial.C_mul_monomial]
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      change (∑ a ∈ P.support.attach, MvPolynomial.monomial a.val (P.coeff a)) = P
      exact (Finset.sum_attach P.support (fun a : U →₀ ℕ =>
        MvPolynomial.monomial a (P.coeff a))).trans P.as_sum.symm

/-- Rational-function relations are the saturation of the regular
orbit ideal by nonzero polynomials in the orbit variables. -/
def RaySaturatedRelation {I U : Type} (q : I → ℕ) (α : K)
    (L : Ideal (MvPolynomial U (RayOrbitRing q α))) (P : MvPolynomial U (FractionRing (MvPolynomial I K))) : Prop :=
  ∃ (D : MvPolynomial I K) (Q : MvPolynomial U (RayOrbitRing q α)), Q ∈ L ∧ D ≠ 0 ∧
    MvPolynomial.map (rayOrbitToFraction q α) Q = MvPolynomial.C (algebraMap _ _ D) * P

/-- The saturated orbit ideal agrees with the rational evaluation
kernel whenever the regular coefficient evaluation does. -/
theorem raySaturatedRelation_iff_germ {I U : Type} {l : Filter ℕ} [l.NeBot]
    (q : I → ℕ) (α : K) (L : Ideal (MvPolynomial U (RayOrbitRing q α)))
    (e : FractionRing (MvPolynomial I K) →+* Filter.Germ l ℂ)
    (x : U → Filter.Germ l ℂ)
    (correspondence : ∀ Q : MvPolynomial U (RayOrbitRing q α), Q ∈ L ↔
      MvPolynomial.eval₂Hom (e.comp (rayOrbitToFraction q α)) x Q = 0)
    (P : MvPolynomial U (FractionRing (MvPolynomial I K))) :
    RaySaturatedRelation q α L P ↔ MvPolynomial.eval₂Hom e x P = 0 := by
  let f := MvPolynomial.eval₂Hom e x
  constructor
  · rintro ⟨D, Q, hQ, dn, clear⟩
    have mapped : f (MvPolynomial.map (rayOrbitToFraction q α) Q) = 0 := by
      exact (MvPolynomial.eval₂Hom_map_hom (rayOrbitToFraction q α) x e Q).trans
        ((correspondence Q).mp hQ)
    have unit : IsUnit (e (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) D)) :=
      (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr dn)).map e
    rw [clear, map_mul, MvPolynomial.eval₂Hom_C] at mapped
    exact unit.mul_left_cancel (mapped.trans (mul_zero _).symm)
  · intro hp
    obtain ⟨D, Q, dn, clear⟩ := rayOrbit_clearFractionCoefficients q α P
    refine ⟨D, Q, (correspondence Q).mpr ?_, dn, clear⟩
    rw [← MvPolynomial.eval₂Hom_map_hom, clear, map_mul]
    change f (MvPolynomial.C (algebraMap _ _ D)) * f P = 0
    rw [show f P = 0 from hp, mul_zero]

/-- A regular transport identity extends to the saturated ideal.
The single denominator is transformed by an injective field
endomorphism before it is cancelled. -/
theorem rayOrbitTransport_fraction {I U : Type} [Fintype I] [Fintype U]
    (q d : I → ℕ) (hq : ∀ i, 0 < q i) (α : K)
    (L : Ideal (MvPolynomial (U × U) (RayOrbitRing q α)))
    (B : Matrix U U (RayOrbitRing q α))
    (C : Matrix U U (AlgebraicClosure (FractionRing (MvPolynomial I K))))
    (transport : let F := FractionRing (MvPolynomial I K)
      let a := (algebraMap F (AlgebraicClosure F)).comp (rayOrbitToFraction q α)
      ∀ Q ∈ L, MvPolynomial.eval₂Hom (a.comp (rayAdvanceRegular q d α))
        (fun ij => (C * B.map a) ij.1 ij.2) Q = 0)
    (P : MvPolynomial (U × U) (FractionRing (MvPolynomial I K)))
    (member : RaySaturatedRelation q α L P) :
    let F := FractionRing (MvPolynomial I K)
    let a := (algebraMap F (AlgebraicClosure F)).comp (rayOrbitToFraction q α)
    MvPolynomial.eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp (rayAdvanceFraction q d hq))
      (fun ij => (C * B.map a) ij.1 ij.2) P = 0 := by
  obtain ⟨D, Q, hQ, dn, clear⟩ := member
  let F := FractionRing (MvPolynomial I K)
  let inK := algebraMap F (AlgebraicClosure F)
  let a := inK.comp (rayOrbitToFraction q α)
  let f := MvPolynomial.eval₂Hom (inK.comp (rayAdvanceFraction q d hq)) fun ij : U × U =>
    (C * B.map a) ij.1 ij.2
  have eq := congrArg f clear
  have left : f (MvPolynomial.map (rayOrbitToFraction q α) Q) = 0 := by
    dsimp only [f]
    rw [MvPolynomial.eval₂Hom_map_hom, RingHom.comp_assoc, rayAdvanceFraction_comp,
      ← RingHom.comp_assoc]
    exact transport Q hQ
  rw [left, map_mul, MvPolynomial.eval₂Hom_C] at eq
  have nz : (inK.comp (rayAdvanceFraction q d hq)) (algebraMap (MvPolynomial I K) F D) ≠ 0 := by
    exact (map_ne_zero (inK.comp (rayAdvanceFraction q d hq))).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr dn)
  exact (mul_eq_zero.mp eq.symm).resolve_left nz

end ArticleI.Manuscript
