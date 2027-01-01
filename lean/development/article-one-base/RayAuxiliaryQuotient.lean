import RayAuxiliaryDimension
import RayAuxiliaryBidegree
import RayAuxiliaryFiltration
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The bounded auxiliary spaces are realized as images in the actual
polynomial ideal quotient over the field of rational functions. -/

namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

abbrev RayAuxiliaryField (K Z : Type) [Field K] := FractionRing (MvPolynomial Z K)

abbrev RayAuxiliaryIdeal (K Y Z : Type) [Field K] :=
  Ideal (MvPolynomial Y (RayAuxiliaryField K Z))

abbrev RayAuxiliaryRingQuotient {K Y Z : Type} [Field K]
    (J : RayAuxiliaryIdeal K Y Z) :=
  MvPolynomial Y (RayAuxiliaryField K Z) ⧸ J

noncomputable def rayAuxiliaryBidegreeSpace (K Y Z : Type) [Field K] (D H : ℕ) :
    Submodule K (MvPolynomial Y (MvPolynomial Z K)) :=
  (restrictTotalDegree Y (MvPolynomial Z K) D).restrictScalars K ⊓
    coeffsIn Y (RayDegreeSpace Z K H)

theorem mem_rayAuxiliaryBidegreeSpace {K Y Z : Type} [Field K] {D H : ℕ}
    (P : MvPolynomial Y (MvPolynomial Z K)) :
    P ∈ rayAuxiliaryBidegreeSpace K Y Z D H ↔
      P.totalDegree ≤ D ∧ ∀ a, (P.coeff a).totalDegree ≤ H := by
  change (P ∈ restrictTotalDegree _ _ _ ∧ P ∈ coeffsIn _ _) ↔ _
  rw [mem_restrictTotalDegree, mem_coeffsIn]
  simp only [RayDegreeSpace, mem_restrictTotalDegree]

noncomputable def rayAuxiliaryQuotientMap {K Y Z : Type} [Field K]
    (J : RayAuxiliaryIdeal K Y Z) :
    MvPolynomial Y (MvPolynomial Z K) →ₐ[K] RayAuxiliaryRingQuotient J :=
  ((Ideal.Quotient.mkₐ (RayAuxiliaryField K Z) J).restrictScalars K).comp
    (MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom K (MvPolynomial Z K) (RayAuxiliaryField K Z)))

noncomputable def rayAuxiliaryQuotientSpace {K Y Z : Type} [Field K]
    (J : RayAuxiliaryIdeal K Y Z) (D H : ℕ) :
    Submodule K (RayAuxiliaryRingQuotient J) :=
  (rayAuxiliaryBidegreeSpace K Y Z D H).map (rayAuxiliaryQuotientMap J).toLinearMap

noncomputable def rayAuxiliaryMonomialMap {K Y Z : Type} [Field K] (J : RayAuxiliaryIdeal K Y Z)
    (D : ℕ) [Fintype (RayAuxiliaryExponent Y D)] :
    (RayAuxiliaryExponent Y D → RayAuxiliaryField K Z) →ₗ[RayAuxiliaryField K Z]
      RayAuxiliaryRingQuotient J where
  toFun x := ∑ a, x a • (Ideal.Quotient.mk J (monomial a.val 1))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

noncomputable def rayAuxiliaryBoundedMap {K Y Z : Type} [Field K] (J : RayAuxiliaryIdeal K Y Z)
    (D H : ℕ) [Fintype (RayAuxiliaryExponent Y D)] :
    (RayAuxiliaryExponent Y D → RayDegreeSpace Z K H) →ₗ[K] RayAuxiliaryRingQuotient J :=
  ((rayAuxiliaryMonomialMap J D).restrictScalars K).comp (rayBoundedCoefficientEmbedding H)

private theorem rayAuxiliaryBoundedMap_expand {K Y Z : Type} [Field K] (J : RayAuxiliaryIdeal K Y Z)
    (D H : ℕ) [Fintype (RayAuxiliaryExponent Y D)] (v : RayAuxiliaryExponent Y D → RayDegreeSpace Z K H) :
    rayAuxiliaryBoundedMap J D H v =
      rayAuxiliaryQuotientMap J (∑ a, monomial a.val (v a).val) := by
  classical
  rw [map_sum]
  change (∑ a, algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z) (v a).val •
    Ideal.Quotient.mk J (monomial a.val 1)) = _
  apply Finset.sum_congr rfl
  intro a _
  change _ = Ideal.Quotient.mk J
    ((MvPolynomial.map (algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z)))
      (monomial a.val (v a).val))
  rw [MvPolynomial.map_monomial]
  change _ = (Ideal.Quotient.mkₐ (RayAuxiliaryField K Z) J)
    (monomial a.val (algebraMap (MvPolynomial Z K) (RayAuxiliaryField K Z) (v a).val))
  change (_ • (Ideal.Quotient.mkₐ (RayAuxiliaryField K Z) J) (monomial a.val 1)) = _
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

private theorem rayAuxiliaryBidegree_expand_mem {K Y Z : Type} [Field K] (D H : ℕ)
    [Fintype (RayAuxiliaryExponent Y D)] (v : RayAuxiliaryExponent Y D → RayDegreeSpace Z K H) :
    (∑ a, monomial a.val (v a).val) ∈ rayAuxiliaryBidegreeSpace K Y Z D H := by
  classical
  apply Submodule.sum_mem
  intro a _
  apply (mem_rayAuxiliaryBidegreeSpace _).2
  refine ⟨(totalDegree_monomial_le _ _).trans a.property, fun b => ?_⟩
  rw [coeff_monomial]
  split_ifs
  · exact (mem_restrictTotalDegree _ _ _).1 (v a).property
  · simp

theorem rayAuxiliaryBoundedMap_range {K Y Z : Type} [Field K] [Fintype Y] [DecidableEq Y]
    (J : RayAuxiliaryIdeal K Y Z) (D H : ℕ) :
    letI : Fintype (RayAuxiliaryExponent Y D) := @Fintype.ofFinite _ (rayAuxiliaryExponent_finite Y D)
    (rayAuxiliaryBoundedMap J D H).range = rayAuxiliaryQuotientSpace J D H := by
  classical
  let _ : Finite (RayAuxiliaryExponent Y D) := rayAuxiliaryExponent_finite Y D
  let _ : Fintype (RayAuxiliaryExponent Y D) := Fintype.ofFinite _
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨_, rayAuxiliaryBidegree_expand_mem D H v, ?_⟩
    exact (rayAuxiliaryBoundedMap_expand J D H v).symm
  · rintro ⟨P, hP, rfl⟩
    have degree := (mem_rayAuxiliaryBidegreeSpace P).1 hP
    let v (a : RayAuxiliaryExponent Y D) : RayDegreeSpace Z K H :=
      ⟨P.coeff a.val, (mem_restrictTotalDegree _ _ _).2 (degree.2 _)⟩
    refine ⟨v, (rayAuxiliaryBoundedMap_expand J D H v).trans ?_⟩
    exact congrArg (rayAuxiliaryQuotientMap J) (rayAuxiliaryCoefficient_eq P D degree.1).symm

theorem rayAuxiliaryQuotientSpace_finite {K Y Z : Type} [Field K] [Fintype Y] [DecidableEq Y]
    [Finite Z] (J : RayAuxiliaryIdeal K Y Z) (D H : ℕ) :
    Module.Finite K (rayAuxiliaryQuotientSpace J D H) := by
  let _ : Finite (RayAuxiliaryExponent Y D) := rayAuxiliaryExponent_finite Y D
  let _ : Fintype (RayAuxiliaryExponent Y D) := Fintype.ofFinite _
  rw [← rayAuxiliaryBoundedMap_range J D H]
  exact Module.Finite.range _

noncomputable def rayAuxiliaryRationalRank {K Y Z : Type} [Field K] [Fintype Y] [DecidableEq Y]
    (J : RayAuxiliaryIdeal K Y Z) (D : ℕ) : ℕ :=
  letI : Fintype (RayAuxiliaryExponent Y D) := @Fintype.ofFinite _ (rayAuxiliaryExponent_finite Y D)
  Module.finrank (RayAuxiliaryField K Z) (rayAuxiliaryMonomialMap J D).range

theorem rayAuxiliaryQuotientSpace_rank {K Y Z : Type} [Field K] [Fintype Y] [DecidableEq Y]
    [Finite Z] (J : RayAuxiliaryIdeal K Y Z) (D : ℕ) :
    ∃ c : ℕ, ∀ H : ℕ,
      rayAuxiliaryRationalRank J D * Module.finrank K (RayDegreeSpace Z K H) ≤
        Module.finrank K (rayAuxiliaryQuotientSpace J D H) ∧
      Module.finrank K (rayAuxiliaryQuotientSpace J D H) ≤
        rayAuxiliaryRationalRank J D * Module.finrank K (RayDegreeSpace Z K (H + c)) := by
  classical
  let _ : Finite (RayAuxiliaryExponent Y D) := rayAuxiliaryExponent_finite Y D
  let _ : Fintype (RayAuxiliaryExponent Y D) := Fintype.ofFinite _
  let M := rayAuxiliaryMonomialMap J D
  obtain ⟨c, estimates⟩ := rayBoundedOrbitRelations_degreeRanks (K := K) (Z := Z) M.ker
  refine ⟨c, fun H => ?_⟩
  have rank := M.quotKerEquivRange.finrank_eq
  have dim := (rayAuxiliaryBoundedMap J D H).quotKerEquivRange.finrank_eq
  change Module.finrank (RayAuxiliaryField K Z) _ = rayAuxiliaryRationalRank J D at rank
  have eq : (rayAuxiliaryBoundedMap J D H).ker =
      (M.ker.restrictScalars K).comap (rayBoundedCoefficientEmbedding H) := rfl
  rw [eq, rayAuxiliaryBoundedMap_range J D H] at dim
  have bounds := estimates H
  dsimp only at bounds
  rw [rank, dim] at bounds
  exact bounds

end ArticleI.Manuscript
