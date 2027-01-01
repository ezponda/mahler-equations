import RayLiftedRows
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Independent affine combinations of an algebraically independent
family are algebraically independent. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators Matrix

set_option autoImplicit false
set_option maxHeartbeats 4100000

theorem rayAffineIndependence {F E I J : Type} [Field F] [Field E] [Algebra F E]
    [Fintype I] [Fintype J] (M : Matrix I J F) (b : I → F) (ind : LinearIndependent F M.row)
    (x : J → E) (xInd : AlgebraicIndependent F x) :
    AlgebraicIndependent F (fun i => algebraMap F E (b i) + ∑ j, M i j • x j) := by
  classical
  obtain ⟨N, right⟩ := rayIndependentRows_rightInverse M ind
  let yi (i : I) := X i - C (b i)
  let L : MvPolynomial I F →ₐ[F] MvPolynomial J F :=
    aeval (fun i => C (b i) + ∑ j, C (M i j) * X j)
  let R : MvPolynomial J F →ₐ[F] MvPolynomial I F :=
    aeval (fun j => ∑ i, C (N j i) * yi i)
  have split : R.comp L = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change R (L (X i)) = X i
    change R (aeval _ (X i)) = _
    rw [aeval_X, map_add, aeval_C, map_sum]
    rw [show (algebraMap F (MvPolynomial I F)) (b i) = C (b i) from rfl]
    have combo : ∑ j, R (C (M i j) * X j) = yi i := by
      calc
        _ = ∑ j, ∑ k, (C (M i j * N j k)) * yi k := by
          apply Finset.sum_congr rfl
          intro j _
          change aeval (fun j => ∑ i, C (N j i) * yi i) (C (M i j) * X j) = _
          simp only [map_mul, aeval_C, aeval_X, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by
            change C (M i j) * (C (N j k) * yi k) = C (M i j) * C (N j k) * yi k
            exact (mul_assoc _ _ _).symm)
        _ = ∑ k, C ((M*N) i k) * yi k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
        _ = yi i := by rw [right]; simp [Matrix.one_apply]
    rw [combo]
    simp [yi, add_comm]
  have inj : Function.Injective L := by
    intro p q eq
    have read (u : MvPolynomial I F) : R (L u) = u := DFunLike.congr_fun split u
    exact (read p).symm.trans ((congrArg R eq).trans (read q))
  have identity : (aeval x).comp L = aeval (fun i => algebraMap F E (b i) + ∑ j, M i j • x j) := by
    apply MvPolynomial.algHom_ext
    intro i
    change (aeval x) (L (X i)) = _
    change (aeval x) (aeval _ (X i)) = _
    simp [aeval_X, Algebra.smul_def]
  rw [AlgebraicIndependent, ← identity]
  exact (show Function.Injective (aeval x) from xInd).comp inj

end ArticleI.Manuscript
