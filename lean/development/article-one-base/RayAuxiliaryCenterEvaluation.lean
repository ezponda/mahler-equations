import RayAuxiliaryEvaluationNaturality
import RayAuxiliaryOrbitOverField

/-! Flipping the two polynomial alphabets for the Taylor truncation
and enlarging the coefficient field preserve the central value. -/
namespace ArticleI.Manuscript

open MvPolynomial

set_option autoImplicit false

theorem rayAuxiliaryFlip_eval₂ {K E Y Z : Type} [CommSemiring K] [CommSemiring E]
    (e : K →+* E) (y : Y → E) (z : Z → E) (P : MvPolynomial Y (MvPolynomial Z K)) :
    eval₂ (eval₂Hom e y) z (commAlgEquiv K Y Z P) = eval₂ (eval₂Hom e z) y P := by
  let f : MvPolynomial Y (MvPolynomial Z K) →+* E :=
    (eval₂Hom (eval₂Hom e y) z).comp (commAlgEquiv K Y Z).toRingHom
  let g : MvPolynomial Y (MvPolynomial Z K) →+* E := eval₂Hom (eval₂Hom e z) y
  have eq : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro R
      change eval₂Hom (eval₂Hom e y) z (commAlgEquiv K Y Z (C R)) =
        eval₂Hom (eval₂Hom e z) y (C R)
      rw [commAlgEquiv_C, eval₂Hom_C]
      have h : (eval₂Hom (eval₂Hom e y) z).comp (MvPolynomial.map C) = eval₂Hom e z := by
        apply MvPolynomial.ringHom_ext <;> simp [RingHom.comp_apply]
      exact DFunLike.congr_fun h R
    · intro j
      change eval₂Hom (eval₂Hom e y) z (commAlgEquiv K Y Z (X j)) =
        eval₂Hom (eval₂Hom e z) y (X j)
      simp
  exact DFunLike.congr_fun eq P

theorem rayAuxiliaryMixed_eval₂_map {F K E Y Z : Type}
    [CommSemiring F] [CommSemiring K] [CommSemiring E]
    (ι : F →+* K) (e : K →+* E) (y : Y → E) (z : Z → E)
    (P : MvPolynomial Y (MvPolynomial Z F)) :
    eval₂ (eval₂Hom e y) z (commAlgEquiv K Y Z (MvPolynomial.map (MvPolynomial.map ι) P)) =
      eval₂ (eval₂Hom (e.comp ι) z) y P := by
  rw [rayAuxiliaryFlip_eval₂]
  change eval₂Hom (eval₂Hom e z) y (MvPolynomial.map (MvPolynomial.map ι) P) = _
  rw [eval₂Hom_map_hom]
  have coefficient : (eval₂Hom e z).comp (MvPolynomial.map ι) = eval₂Hom (e.comp ι) z := by
    apply MvPolynomial.ringHom_ext <;> simp [RingHom.comp_apply]
  rw [coefficient]
  rfl

end ArticleI.Manuscript
