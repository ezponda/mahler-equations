import RayLaurentAffineRigidity
import RayAffineGradient
import RayPolynomialAffineCriterion
import Mathlib.Algebra.MvPolynomial.CommRing


/-! An eigenrelation of minimal total degree for the semilinear
action on a one-base system must be affine. -/
namespace ArticleI.Manuscript

open MvPolynomial HahnSeries
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem rayLaurentMinimalEigenrelation_affine {K F S : Type}
    [Field K] [CharZero K] [Field F] [CharZero F] [Fintype S]
    (q : ℕ) (hq : 2 ≤ q) (j : K →+* F) (ι : F →+* K⟦ℤ⟧) (σ : F →+* F)
    (commute : ι.comp σ = (rayLaurentDilation K q hq).comp ι)
    (constants : ι.comp j = HahnSeries.C)
    (B : Matrix S S K) (b : S → F) (f : S → K⟦ℤ⟧)
    (step : ∀ i, rayLaurentDilation K q hq (f i) = ι (b i) + ∑ k, B i k • f k)
    (P : MvPolynomial S F) (positive : 0 < P.totalDegree) (c : K) (nonzero : c ≠ 0)
    (eigen : raySemilinearAffine σ (B.map j) b P = C (j c) * P)
    (minimal : ∀ Q : MvPolynomial S F, Q ≠ 0 → eval₂Hom ι f Q = 0 →
      P.totalDegree ≤ Q.totalDegree) :
    P.totalDegree ≤ 1 := by
  let δ := rayLaurentDilation K q hq
  let v (i : S) := eval₂Hom ι f (pderiv i P)
  have read (a : K) : ι (j a) = HahnSeries.C a := DFunLike.congr_fun constants a
  have step' (i : S) :
      δ (f i) = ι (b i) + ∑ k, ι ((B.map j) i k) * f k := by
    simpa only [Matrix.map_apply, read, HahnSeries.C_mul_eq_smul] using step i
  have eq (i : S) : ∑ k, B k i • δ (v k) = c • v i := by
    simpa only [v, Matrix.map_apply, read, HahnSeries.C_mul_eq_smul] using
      raySemilinearAffine_gradientValues σ δ ι commute (B.map j) b f step' P (j c) eigen i
  have gradient := rayLaurentGradientRigidity q hq B c nonzero v eq
  apply rayPolynomialTotalDegree_of_constantPartials
  intro i
  let a := j ((v i).coeff 0)
  refine ⟨a, sub_eq_zero.mp ?_⟩
  by_contra hn
  have zero : eval₂Hom ι f (pderiv i P - C a) = 0 := by
    rw [map_sub, eval₂Hom_C]
    change v i - ι (j ((v i).coeff 0)) = 0
    rw [read, ← gradient i, sub_self]
  have low := minimal (pderiv i P - C a) hn zero
  have upper := totalDegree_sub_C_le (pderiv i P) a
  exact (not_lt_of_ge (low.trans upper)) (rayPolynomialPartial_degree P i positive)

end ArticleI.Manuscript
