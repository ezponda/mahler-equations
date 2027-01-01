import RayAuxiliaryGaugeQuotient
import Mathlib.Algebra.Module.Projective

/-! Form the simultaneous Padé auxiliary in the complement to the
original ideal, using the normalized ideal for the Taylor equations. -/

namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

noncomputable def rayAuxiliaryPolynomialSeries {K Y Z : Type} [Field K] :
    MvPolynomial Y (MvPolynomial Z K) →ₗ[K] MvPowerSeries Z (MvPolynomial Y K) :=
  let coeMap : MvPolynomial Z (MvPolynomial Y K) →ₗ[MvPolynomial Y K]
      MvPowerSeries Z (MvPolynomial Y K) :=
    { toFun := fun P => (P : MvPowerSeries Z (MvPolynomial Y K))
      map_add' := MvPolynomial.coe_add
      map_smul' := fun c P => MvPolynomial.coe_smul P c }
  (coeMap.restrictScalars K).comp (commAlgEquiv K Y Z).toLinearEquiv.toLinearMap

theorem rayAuxiliaryPolynomialSeries_coeff_degree {K Y Z : Type} [Field K]
    (P : MvPolynomial Y (MvPolynomial Z K)) (D : ℕ) (hP : P.totalDegree ≤ D) (a : Z →₀ ℕ) :
    (MvPowerSeries.coeff a (rayAuxiliaryPolynomialSeries P)).totalDegree ≤ D := by
  change ((commAlgEquiv K Y Z P).coeff a).totalDegree ≤ D
  rw [totalDegree, Finset.sup_le_iff]
  intro b hb
  have coeff : (P.coeff b).coeff a ≠ 0 :=
    (rayAuxiliaryFlip_coefficient P b a) ▸ mem_support_iff.mp hb
  exact (le_totalDegree (mem_support_iff.mpr (fun zero => coeff (by simp [zero])))).trans hP

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- For every sufficiently large orbit degree, construct a nonzero
tuple of bounded polynomials whose truncation belongs to the
normalized relation ideal. Each nonzero component lies outside the
original ideal. -/
theorem rayAuxiliary_exists_of_gauge {K L Z : Type} [Field K] [Fintype L] [DecidableEq L]
    [Nonempty L] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (B D : Matrix L L K) (hBD : B*D = 1) (hDB : D*B = 1)
    (I : RayAuxiliaryIdeal K (L × L) Z)
    (hI : (1 : MvPolynomial (L × L) (RayAuxiliaryField K Z)) ∉ I)
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (budget : (2 * Fintype.card (L × L) + 1) ^ Fintype.card (L × L) *
      (2 * a * Fintype.card Z) ^ Fintype.card Z < d + 1)
    (F : MvPowerSeries Z (MvPolynomial (L × L) K))
    (linear : ∀ u, (MvPowerSeries.coeff u F).totalDegree ≤ 1) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      ∃ P : Fin (d + 1) → rayAuxiliaryBidegreeSpace K (L × L) Z (Fintype.card (L × L) * d) H,
        P ≠ 0 ∧
        (∀ j, rayAuxiliaryQuotientMap I (P j).val = 0 → P j = 0) ∧
        rayAuxiliaryQuotientMap (rayAuxiliaryGaugeIdeal B I)
          (commAlgEquiv K Z (L × L) (rayAuxiliaryTruncate (a * H) F
            (fun j => rayAuxiliaryPolynomialSeries (P j).val))) = 0 := by
  classical
  obtain ⟨H₀, bounds⟩ := rayAuxiliaryGaugeQuotientSpace_strict B D hBD hDB I hI a d ha hd budget
  refine ⟨max H₀ 1, fun H hH => ?_⟩
  let m := Fintype.card (L × L)
  let p := a * H
  let J := rayAuxiliaryGaugeIdeal B I
  let V := rayAuxiliaryBidegreeSpace K (L × L) Z (m*d) H
  let W := rayAuxiliaryQuotientSpace J (2*m*d) (p-1)
  let S := rayAuxiliaryQuotientSpace I (m*d) H
  let q : V →ₗ[K] S := ((rayAuxiliaryQuotientMap I).toLinearMap.comp V.subtype).codRestrict S
    (fun P => Submodule.mem_map_of_mem P.property)
  have onto : Function.Surjective q := by
    rintro ⟨x, ⟨P, hP, rfl⟩⟩
    exact ⟨⟨P, hP⟩, rfl⟩
  obtain ⟨lift, split⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  have rightInv : Function.RightInverse lift q := LinearMap.ext_iff.1 split
  let _ : Module.Finite K W := rayAuxiliaryQuotientSpace_finite J _ _
  let _ : Module.Finite K S := rayAuxiliaryQuotientSpace_finite I _ _
  have strict : Module.finrank K W < Module.finrank K (Fin (d+1) → S) := by
    rw [Module.finrank_pi_fintype]
    simpa [W, S, J, m, p] using bounds H ((le_max_left _ _).trans hH)
  have hp : 0 < p := Nat.mul_pos ha (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hH))
  have hm : 1 ≤ m := Fintype.card_pos
  have images (v : Fin (d+1) → S) :
      rayAuxiliaryQuotientMap J (commAlgEquiv K Z (L × L) (rayAuxiliaryTruncate p F
        (fun j => rayAuxiliaryPolynomialSeries (lift (v j)).val))) ∈ W := by
    apply Submodule.mem_map_of_mem
    apply (mem_rayAuxiliaryBidegreeSpace _).2
    have deg (j) (u) : (MvPowerSeries.coeff u
        (rayAuxiliaryPolynomialSeries (lift (v j)).val)).totalDegree ≤ m*d :=
      rayAuxiliaryPolynomialSeries_coeff_degree _ _ ((mem_rayAuxiliaryBidegreeSpace _).1 (lift (v j)).property).1 u
    obtain ⟨inner, outer⟩ := rayTruncatedAuxiliary_flip_degree p (m*d) hp F linear _ deg
    refine ⟨inner.trans ?_, outer⟩
    rw [two_mul, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left d hm) _
  let incl : S →ₗ[K] MvPolynomial (L × L) (MvPolynomial Z K) := V.subtype.comp lift
  let L₁ : (Fin (d+1) → S) →ₗ[K] (Fin (d+1) → MvPowerSeries Z (MvPolynomial (L × L) K)) :=
    LinearMap.pi fun j => (rayAuxiliaryPolynomialSeries.comp incl).comp (LinearMap.proj j)
  let L₂ := (rayAuxiliaryTruncate (d := d) p F).restrictScalars K
  let L₃ := (commAlgEquiv K Z (L × L)).toLinearEquiv.toLinearMap
  let tran := ((rayAuxiliaryQuotientMap J).toLinearMap.comp (L₃.comp (L₂.comp L₁))).codRestrict W images
  have not_inj : ¬ Function.Injective tran := fun h =>
    strict.not_ge (LinearMap.finrank_le_finrank_of_injective h)
  have haveKer : ∃ v, v ≠ 0 ∧ tran v = 0 := by
    by_contra! h
    apply not_inj
    intro x y heq
    have eq : tran (x-y) = 0 := by rw [map_sub, heq, sub_self]
    by_contra ne
    exact h (x-y) (sub_ne_zero.mpr ne) eq
  obtain ⟨v, vn, vz⟩ := haveKer
  refine ⟨fun j => lift (v j), ?_, ?_, congrArg Subtype.val vz⟩
  · intro eq
    apply vn
    funext j
    apply rightInv.injective
    exact (congrFun eq j).trans lift.map_zero.symm
  · intro j hz
    have read : q (lift (v j)) = 0 := Subtype.ext hz
    rw [rightInv (v j)] at read
    change lift (v j) = 0
    rw [read, map_zero]

end ArticleI.Manuscript
