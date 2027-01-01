import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Matrix.Mul

/-! The gradient transformation in the functional independence
argument for an affine constant-matrix Mahler system. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable def raySemilinearAffine {I F : Type} [Fintype I] [CommSemiring F]
    (σ : F →+* F) (A : Matrix I I F) (b : I → F) : MvPolynomial I F →+* MvPolynomial I F :=
  eval₂Hom (C.comp σ) (fun i => C (b i) + ∑ j, C (A i j) * X j)

theorem raySemilinearAffine_pderiv {I F : Type} [Fintype I] [CommSemiring F]
    (σ : F →+* F) (A : Matrix I I F) (b : I → F) (P : MvPolynomial I F) (i : I) :
    pderiv i (raySemilinearAffine σ A b P) =
      ∑ j, C (A j i) * raySemilinearAffine σ A b (pderiv j P) := by
  classical
  let T := raySemilinearAffine σ A b
  have tx (j : I) : T (X j) = C (b j) + ∑ k, C (A j k) * X k := by
    exact eval₂Hom_X' _ _ _
  have tc (c : F) : T (C c) = C (σ c) := by exact eval₂Hom_C _ _ _
  have dx (j : I) : pderiv i (T (X j)) = C (A j i) := by
    rw [tx, map_add, pderiv_C, zero_add, map_sum]
    simp only [pderiv_C_mul, pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ h
      simp [Pi.single_apply, h]
    · simp
  change pderiv i (T P) = _
  induction P using MvPolynomial.induction_on with
  | C c => simp [tc]
  | add P Q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X P j hp =>
    rw [map_mul, pderiv_mul, hp, dx]
    simp only [pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    · rw [Finset.sum_eq_single j]
      · simp [T, mul_comm]
      · intro k _ h
        simp [pderiv_X, Pi.single_apply, h, h.symm]
      · simp

theorem raySemilinearAffine_eval {I F E : Type} [Fintype I] [CommSemiring F] [CommSemiring E]
    (σ : F →+* F) (δ : E →+* E) (ι : F →+* E) (commute : ι.comp σ = δ.comp ι)
    (A : Matrix I I F) (b : I → F) (v : I → E)
    (step : ∀ i, δ (v i) = ι (b i) + ∑ j, ι (A i j)*v j) :
    (eval₂Hom ι v).comp (raySemilinearAffine σ A b) = δ.comp (eval₂Hom ι v) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [raySemilinearAffine, RingHom.comp_apply]
    exact DFunLike.congr_fun commute c
  · intro i
    simpa [raySemilinearAffine, RingHom.comp_apply] using (step i).symm

theorem raySemilinearAffine_gradientValues {I F E : Type} [Fintype I] [CommSemiring F] [CommSemiring E]
    (σ : F →+* F) (δ : E →+* E) (ι : F →+* E) (commute : ι.comp σ = δ.comp ι)
    (A : Matrix I I F) (b : I → F) (v : I → E)
    (step : ∀ i, δ (v i) = ι (b i) + ∑ j, ι (A i j)*v j)
    (P : MvPolynomial I F) (c : F) (invariant : raySemilinearAffine σ A b P = C c * P) :
    ∀ i, ∑ j, ι (A j i) * δ (eval₂Hom ι v (pderiv j P)) =
      ι c * eval₂Hom ι v (pderiv i P) := by
  intro i
  have e := congrArg (fun Q => eval₂Hom ι v (pderiv i Q)) invariant
  change (eval₂Hom ι v) (pderiv i (raySemilinearAffine σ A b P)) =
    (eval₂Hom ι v) (pderiv i (C c * P)) at e
  rw [raySemilinearAffine_pderiv, pderiv_C_mul, map_sum, map_mul, eval₂Hom_C] at e
  have transition := raySemilinearAffine_eval σ δ ι commute A b v step
  have switched (Q : MvPolynomial I F) :
      eval₂Hom ι v (raySemilinearAffine σ A b Q) = δ (eval₂Hom ι v Q) :=
    DFunLike.congr_fun transition Q
  simpa only [map_mul, eval₂Hom_C, switched] using e

end ArticleI.Manuscript
