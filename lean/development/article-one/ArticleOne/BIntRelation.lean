import ArticleOne.BMargin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {I : Type}

theorem integer_relation (x : I → ℂ) (dep : ¬ AlgebraicIndependent K x) :
    ∃ P : MvPolynomial I ℤ, P ≠ 0 ∧
      (map (Int.castRingHom K) P).eval₂ embed x = 0 := by
  have dep' : ¬ AlgebraicIndependent ℤ x := by
    intro h
    apply dep
    have : Algebra.IsAlgebraic ℤ ℚ := ⟨fun z => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (Algebra.IsAlgebraic.isAlgebraic z)⟩
    have q : AlgebraicIndependent ℚ x := h.extendScalars _
    exact q.extendScalars _
  rw [algebraicIndependent_iff_injective_aeval,Function.Injective] at dep'
  push Not at dep'
  obtain ⟨P,Q,eq,ne⟩ := dep'
  refine ⟨P-Q,sub_ne_zero.mpr ne,?_⟩
  have E : (eval₂Hom embed x).comp (map (Int.castRingHom K)) =
      (aeval x : MvPolynomial I ℤ →ₐ[ℤ] ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    intro i; simp
  exact (DFunLike.congr_fun E (P-Q)).trans (by simp [eq])
end I6B
