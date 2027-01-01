import RayAuxiliaryFiltration
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Ideal.Maps

/-! The normalizing constant matrix acts on the entire relation
ideal by polynomial pullback. This is the change of coefficients
used before forming the Taylor truncation. -/

namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

noncomputable def rayLeftGaugeSubstitution {A L : Type} [CommRing A] [Fintype L]
    (B : Matrix L L A) : MvPolynomial (L × L) A →ₐ[A] MvPolynomial (L × L) A :=
  aeval (fun (ij : L × L) => ∑ k, C (B ij.1 k) * X (k,ij.2))

theorem rayLeftGaugeSubstitution_eval {A R L : Type} [CommRing A] [CommRing R] [Fintype L]
    (B : Matrix L L A) (f : A →+* R) (Y : Matrix L L R)
    (Q : MvPolynomial (L × L) A) :
    eval₂Hom f (fun ij => Y ij.1 ij.2) (rayLeftGaugeSubstitution B Q) =
      eval₂Hom f (fun ij => (B.map f * Y) ij.1 ij.2) Q := by
  let ev := eval₂Hom f (fun ij : L × L => Y ij.1 ij.2)
  have composition : ev.comp (rayLeftGaugeSubstitution B).toRingHom =
      eval₂Hom f (fun ij => (B.map f * Y) ij.1 ij.2) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev, rayLeftGaugeSubstitution, RingHom.comp_apply]
    · intro ij
      change ev (rayLeftGaugeSubstitution B (X ij)) = _
      rw [rayLeftGaugeSubstitution, aeval_X, map_sum, eval₂Hom_X']
      simp [ev, Matrix.mul_apply]
  exact DFunLike.congr_fun composition Q

/-- After any coefficient substitution, the pullback ideal is
annihilated by the normalized matrix. The normalizing matrix and
the original ideal are fixed before the evaluation. -/
theorem rayLeftGaugeSubstitution_transport {A R L : Type} [CommRing A] [CommRing R] [Fintype L]
    (B : Matrix L L A) (f : A →+* R) (Y : Matrix L L R)
    (I : Ideal (MvPolynomial (L × L) A))
    (annihilates : ∀ P ∈ I, eval₂Hom f (fun ij => Y ij.1 ij.2) P = 0)
    (Q : MvPolynomial (L × L) A)
    (hQ : Q ∈ I.comap (rayLeftGaugeSubstitution B).toRingHom) :
    eval₂Hom f (fun ij => (B.map f * Y) ij.1 ij.2) Q = 0 := by
  rw [← rayLeftGaugeSubstitution_eval]
  exact annihilates _ hQ

theorem rayLeftGaugeSubstitution_totalDegree {A L : Type} [CommRing A] [Fintype L]
    (B : Matrix L L A) (P : MvPolynomial (L × L) A) :
    (rayLeftGaugeSubstitution B P).totalDegree ≤ P.totalDegree := by
  change (bind₁ (fun (ij : L × L) => ∑ k, C (B ij.1 k) * X (k,ij.2)) P).totalDegree ≤ _
  apply rayLinearSubstitution_totalDegree
  intro ij
  apply totalDegree_finsetSum_le
  intro k _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  by_cases hc : Subsingleton A
  · have eq : (X (k,ij.2) : MvPolynomial (L × L) A) = 0 := Subsingleton.elim _ _
    simp [eq]
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hc
    exact (totalDegree_X _).le

end ArticleI.Manuscript
