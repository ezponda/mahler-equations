import ScalarRayRelationIdeal
import RayHomogenization

/-! Regular rational forcing for the companion matrices over the full
product orbit, evaluated through the prescribed embedding. -/
namespace ArticleI.Manuscript
open Polynomial

set_option autoImplicit false

noncomputable def rayBlockOrbitPoint {I : Type} (q : I → ℕ) (α : K) (s : I → ℕ) (i : I) : ℂ :=
  embed (α ^ (q i ^ s i))

abbrev RayOrbitRing {I : Type} (q : I → ℕ) (α : K) :=
  OrbitRegularRing embed (rayBlockOrbitPoint q α)

noncomputable def rayOrbitConstant {I : Type} (q : I → ℕ) (α : K) :
    K →+* RayOrbitRing q α :=
  (algebraMap (MvPolynomial I K) (RayOrbitRing q α)).comp MvPolynomial.C

@[simp] theorem rayOrbitConstant_value {I : Type} (q : I → ℕ) (α : K) (s : I → ℕ) (a : K) :
    orbitRegularValue embed (rayBlockOrbitPoint q α) s (rayOrbitConstant q α a) = embed a := by
  simp [rayOrbitConstant, RingHom.comp_apply]

private noncomputable def insertVariable {I : Type} (i : I) :
    Polynomial K →+* MvPolynomial I K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)

private theorem insertVariable_eval {I : Type} (x : I → ℂ) (i : I) (P : Polynomial K) :
    MvPolynomial.eval₂ embed x (insertVariable i P) = P.eval₂ embed (x i) := by
  have eq : (MvPolynomial.eval₂Hom embed x).comp (insertVariable i) =
      Polynomial.eval₂RingHom embed (x i) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [insertVariable, RingHom.comp_apply]
    · simp [insertVariable, RingHom.comp_apply]
  exact DFunLike.congr_fun eq P

/-- A single element of the orbit coefficient ring realizes the
actual forcing series at every point. Its denominator is already
nonzero on the full product orbit before a schedule is chosen. -/
theorem rayOrbitRegularForcing {I : Type} (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (α : K) (inside : InDisc α) (i : I) (R : Series) (rhs : AllowedRHS R) :
    ∃ r : RayOrbitRing q α, ∀ s : I → ℕ, ∃ k : K,
      RegularValue R (α ^ (q i ^ s i)) k ∧
      orbitRegularValue embed (rayBlockOrbitPoint q α) s r = embed k ∧
      HasSum (term R (rayBlockOrbitPoint q α s i)) (embed k) := by
  have converges := rhsConverges rhs
  obtain ⟨_, N, D, repr, roots⟩ := rhs
  have noPole (s : I → ℕ) :
      D.eval₂ embed (rayBlockOrbitPoint q α s i) ≠ 0 := by
    rw [rayBlockOrbitPoint, map_pow]
    exact rayOrbitNoPoles (q i) (hq i) α inside D roots (s i)
  let denom : orbitDenominators embed (rayBlockOrbitPoint q α) :=
    ⟨insertVariable i D, fun s => by rw [insertVariable_eval]; exact noPole s⟩
  let r : RayOrbitRing q α := IsLocalization.mk' _ (insertVariable i N) denom
  refine ⟨r, fun s => ?_⟩
  let β := α ^ (q i ^ s i)
  have noZero : D.eval β ≠ 0 := by
    intro z
    apply noPole s
    change D.eval₂ embed (embed β) = 0
    rw [Polynomial.eval₂_hom, z, map_zero]
  let k := N.eval β / D.eval β
  have reg : RegularValue R β k :=
    ⟨N, D, repr, noZero, (div_mul_cancel₀ _ noZero).symm⟩
  refine ⟨k, reg, ?_, ?_⟩
  · unfold r orbitRegularValue
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    change MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) (insertVariable i N) =
      MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) (insertVariable i D) * embed k
    rw [insertVariable_eval, insertVariable_eval]
    change N.eval₂ embed (embed β) = D.eval₂ embed (embed β) * embed k
    rw [Polynomial.eval₂_hom, Polynomial.eval₂_hom, ← map_mul, mul_comm, div_mul_cancel₀ _ noZero]
  · have size : ‖embed β‖ < 1 := by
      change ‖embed (α ^ (q i ^ s i))‖ < 1
      rw [map_pow, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) inside.2 (pow_ne_zero _ (by have := hq i; omega))
    have sR := (converges (embed β) size).of_norm.hasSum
    rwa [regularSum reg sR] at sR

end ArticleI.Manuscript
