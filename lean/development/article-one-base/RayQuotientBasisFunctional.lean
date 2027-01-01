import RayQuotientDilation
import RayLaurentRationalField
import RayLaurentAffineDependence
import RayTriangularCoordinate
import RayTriangularBasis
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Independent representatives of a triangular basis of the companion
quotient span are algebraically independent over the rational function
field. -/
namespace ArticleI.Manuscript

open Module MvPolynomial
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 120000
set_option linter.style.haveILetI false

@[instance_reducible] noncomputable def rayLaurentRationalAlgebra : Algebra (FractionRing K[X]) (HahnSeries ℤ K) :=
  rayLaurentRationalField.toAlgebra

theorem rayQuotientBasisFunctional {J : Type} [Fintype J] (q : ℕ) (large : 2 ≤ q)
    (x R : J → Series) (A : Matrix J J K) (unit : Function.Bijective A.mulVec)
    (rat : ∀ i, R i ∈ rational)
    (eq : ∀ i, x i = R i + ∑ j, A i j • V q (x j)) :
    let W := Submodule.span K (Set.range (cl ∘ x))
    letI := rayLaurentRationalAlgebra
    ∃ (n : ℕ) (E : Basis (Fin n) K W) (u : Fin n → Series),
      (∀ i, cl (u i) = (E i : Classes)) ∧
      AlgebraicIndependent (FractionRing K[X]) (fun i => HahnSeries.ofPowerSeries ℤ K (u i)) := by
  classical
  dsimp only
  let W := Submodule.span K (Set.range (cl ∘ x))
  have finite : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range _)
  let pos : 0 < q := by omega
  let M := rayQuotientDilation q pos
  let D : W →ₗ[K] W := (M.comp W.subtype).codRestrict W
    (fun z => rayCompanionSpan_stable q pos x R A unit rat eq z z.property)
  have di : Function.Injective D := fun _ _ h => Subtype.val_injective
    (rayQuotientDilation_injective q pos (congrArg Subtype.val h))
  let n := Module.finrank K W
  letI : IsAlgClosed ℂ := Complex.isAlgClosed
  letI : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  letI : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨e,B,ind,spans,act,tri,diag⟩ := rayTriangularBasis D di n rfl
  let E := Basis.mk ind (le_of_eq spans.symm)
  have basisEq (i : Fin n) : E i = e i := Basis.mk_apply _ _ _
  have representatives (i : Fin n) : ∃ w : Series, cl w = (e i : Classes) :=
    Submodule.Quotient.mk_surjective rational _
  choose u hU using representatives
  refine ⟨n,E,u,fun i => (hU i).trans (congrArg Subtype.val (basisEq i).symm),?_⟩
  let forcing (i : Fin n) := V q (u i) - ∑ j, B i j • u j
  have rationalForcing (i : Fin n) : forcing i ∈ rational := by
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl (V q (u i) - ∑ j, B i j • u j) = 0
    rw [map_sub, map_sum, ← rayQuotientDilation_apply q pos, hU]
    have read := congrArg Subtype.val (act i)
    change M (e i).val = (W.subtype (∑ j, B i j • e j)) at read
    rw [map_sum] at read
    simp only [map_smul] at read ⊢
    simp only [hU]
    exact sub_eq_zero.mpr read
  choose b bDef using fun i => rayLaurentRationalField_of_rational (forcing i) (rationalForcing i)
  let τ := HahnSeries.ofPowerSeries ℤ K
  let f (i : Fin n) := τ (u i)
  let F := FractionRing K[X]
  letI : Algebra F (HahnSeries ℤ K) := rayLaurentRationalAlgebra
  let J := (algebraMap K[X] F).comp Polynomial.C
  have step (i : Fin n) : rayLaurentDilation K q large (f i) = rayLaurentRationalField (b i) + ∑ k, B i k • f k := by
    rw [show f i = τ (u i) from rfl, rayLaurentDilation_powerSeries, bDef]
    change τ (V q (u i)) = τ (V q (u i) - ∑ j, B i j • u j) + _
    rw [map_sub, map_sum]
    have hsmul (j : Fin n) : τ (B i j • u j) = B i j • f j := by
      rw [PowerSeries.smul_eq_C_mul, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    simp only [hsmul, sub_add_cancel]
  change AlgebraicIndependent F f
  apply (injective_iff_map_eq_zero _).mpr
  intro P vanishes
  by_contra pn
  change eval₂Hom rayLaurentRationalField f P = 0 at vanishes
  obtain ⟨c,cn,a,linear⟩ := rayLaurentAffineDependence q large J rayLaurentRationalField
    (rayRationalDilation q pos) (rayLaurentRationalField_dilation q large) rayLaurentRationalField_constant
    B b f step (fun i => (rayTriangularCoordinate J B b tri diag i).1)
    (fun i => (rayTriangularCoordinate J B b tri diag i).2) diag ⟨P,pn,vanishes⟩
  have fromRational : (∑ i, c i • u i) ∈ rational := by
    refine rayLaurentRationalField_to_rational _ a (linear.symm.trans ?_)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [PowerSeries.smul_eq_C_mul, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
  have zero : cl (∑ i, c i • u i) = 0 := (Submodule.Quotient.mk_eq_zero rational).mpr fromRational
  rw [map_sum] at zero
  simp only [map_smul, hU] at zero
  have read : W.subtype (∑ i, c i • e i) = W.subtype 0 := by
    rw [map_sum, map_zero]
    simp only [map_smul]
    change (∑ i, c i • (e i : Classes)) = 0
    exact zero
  exact cn (funext (Fintype.linearIndependent_iff.mp ind c (Subtype.val_injective read)))

end ArticleI.Manuscript
