import ReciprocalSingleFromFunctional
import RayQuotientBasisFunctional
import RayAffineIndependence
import RayLaurentAugmentation

/-! The formal one-base input needed in the reciprocal branch, on
selected coordinates of the original regular companion system. -/
namespace ArticleI.Manuscript

open Module
open scoped BigOperators Polynomial Matrix

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 130000
set_option linter.style.haveILetI false

theorem rayFunctionalConstantSystem : RayFunctionalConstantSystem := by
  classical
  intro q hq I _ g sys U _ pick
  dsimp only
  intro ind
  let J := Σ j : I, Fin (sys.degree j + 1)
  let x (j : J) := V (q ^ j.2.val) (g j.1)
  let W := Submodule.span K (Set.range (cl ∘ x))
  let Y (j : U) : W := ⟨cl (x (pick j)), Submodule.subset_span (Set.mem_range_self (pick j))⟩
  have iY : LinearIndependent K Y := LinearIndependent.of_comp W.subtype ind
  have rat (i : J) : sys.forcing i ∈ rational := by
    obtain ⟨_,N,D,eq,_⟩ := sys.allowed i
    exact ⟨N,D,eq⟩
  obtain ⟨n,E,u,clu,fInd⟩ := rayQuotientBasisFunctional q hq x sys.forcing sys.matrix sys.invertible rat sys.seriesEquation
  let c : Matrix U (Fin n) K := fun i j => E.repr (Y i) j
  have iR : LinearIndependent K c.row := by
    let L : W ≃ₗ[K] (Fin n → K) := E.repr.trans (Finsupp.linearEquivFunOnFinite K K (Fin n))
    change LinearIndependent K (L ∘ Y)
    exact iY.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
  let f (i : U) := x (pick i)
  let r (i : U) := f i - ∑ j, c i j • u j
  have relation (i : U) : r i ∈ rational := by
    have read := congrArg W.subtype (E.sum_repr (Y i))
    rw [map_sum] at read
    simp only [map_smul] at read
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl (f i - ∑ j, c i j • u j) = 0
    rw [map_sub, map_sum]
    simp only [map_smul, clu]
    exact sub_eq_zero.mpr read.symm
  choose a read using fun i => rayLaurentRationalField_of_rational (r i) (relation i)
  let F := FractionRing K[X]
  let H := HahnSeries ℤ K
  letI : Algebra F H := rayLaurentRationalAlgebra
  let Kmap := (algebraMap K[X] F).comp Polynomial.C
  let τ := HahnSeries.ofPowerSeries ℤ K
  let m := c.map Kmap
  have independent : LinearIndependent F m.row := by
    obtain ⟨N,hN⟩ := rayIndependentRows_rightInverse c iR
    have right : m * N.map Kmap = 1 := by
      change c.map Kmap * N.map Kmap = _
      rw [← Matrix.map_mul, hN]
      exact Kmap.mapMatrix.map_one
    apply Matrix.vecMul_injective_iff.mp
    intro a b eq
    have h := congrArg (fun z => z ᵥ* N.map Kmap) eq
    change a ᵥ* m ᵥ* N.map Kmap = b ᵥ* m ᵥ* N.map Kmap at h
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, right, Matrix.vecMul_one, Matrix.vecMul_one] at h
    exact h
  have exactFunctions (i : U) : τ (f i) = algebraMap F H (a i) + ∑ j, m i j • τ (u j) := by
    change τ (f i) = rayLaurentRationalField (a i) + _
    rw [read i]
    have scalar (j : Fin n) : τ (c i j • u j) = m i j • τ (u j) := by
      rw [PowerSeries.smul_eq_C_mul, map_mul, HahnSeries.ofPowerSeries_C, Algebra.smul_def]
      change HahnSeries.C (c i j) * τ (u j) = rayLaurentRationalField (Kmap (c i j)) * τ (u j)
      have s : rayLaurentRationalField (Kmap (c i j)) = HahnSeries.C (c i j) :=
        DFunLike.congr_fun rayLaurentRationalField_constant _
      exact congrArg (fun z => z * τ (u j)) s.symm
    change τ (f i) = τ (f i - ∑ j, c i j • u j) + _
    simp only [map_sub, map_sum, scalar, sub_add_cancel]
  have full := rayAffineIndependence m a independent (fun i => τ (u i)) fInd
  apply rayLaurentAugmentation (x ∘ pick)
  change AlgebraicIndependent F (fun i => τ (f i))
  simpa only [exactFunctions] using full

end ArticleI.Manuscript
