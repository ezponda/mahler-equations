import RayAuxiliaryCoefficientRestriction
import RayAuxiliaryOrbitWitness

/-! Construct the auxiliary over the fixed arithmetic coefficient
field, using the pullback of the actual saturated orbit ideal. -/
namespace ArticleI.Manuscript

open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem rayAuxiliaryFlip_map {L R Y Z : Type} [CommSemiring L] [CommSemiring R]
    (e : L →+* R) (P : MvPolynomial Y (MvPolynomial Z L)) :
    MvPolynomial.map (MvPolynomial.map e) (commAlgEquiv L Y Z P) =
      commAlgEquiv R Y Z (MvPolynomial.map (MvPolynomial.map e) P) := by
  ext a b
  rw [coeff_map, coeff_map, rayAuxiliaryFlip_coefficient, rayAuxiliaryFlip_coefficient,
    coeff_map, coeff_map]

theorem rayAuxiliaryPolynomialSeries_map {L R Y Z : Type} [Field L] [Field R]
    (e : L →+* R) (P : MvPolynomial Y (MvPolynomial Z L)) :
    MvPowerSeries.map (MvPolynomial.map e) (rayAuxiliaryPolynomialSeries P) =
      rayAuxiliaryPolynomialSeries (MvPolynomial.map (MvPolynomial.map e) P) := by
  apply MvPowerSeries.ext
  intro a
  rw [MvPowerSeries.coeff_map]
  change MvPolynomial.map e ((commAlgEquiv L Y Z P).coeff a) = _
  rw [← coeff_map, rayAuxiliaryFlip_map]
  rfl

theorem rayAuxiliary_existsOnOrbit_over {L Z Y : Type} [Field L]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (ι : L →+* K) (q : Z → ℕ) (α : K) (k : ℕ → Z → ℕ) (rows : ℕ → Y × Y → ℂ)
    {U W : Set ℕ} (hW : RayPiecewiseSyndetic W) (sub : W ⊆ U)
    (I : RayAuxiliaryIdeal K (Y × Y) Z)
    (proper : (1 : MvPolynomial (Y × Y) (RayAuxiliaryField K Z)) ∉ I)
    (B D : Matrix Y Y L) (hBD : B*D = 1) (hDB : D*B = 1)
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (budget : (2 * Fintype.card (Y × Y) + 1) ^ Fintype.card (Y × Y) *
      (2 * a * Fintype.card Z) ^ Fintype.card Z < d + 1)
    (F : MvPowerSeries Z (MvPolynomial (Y × Y) L))
    (linear : ∀ u, (MvPowerSeries.coeff u F).totalDegree ≤ 1) :
    let point (t : ℕ) := rayBlockOrbitPoint q α (k t)
    let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
    let J := orbitRelationIdeal coeff rows U
    let changeField := MvPolynomial.map (MvPolynomial.map ι) (σ := Y × Y)
    (∀ T ⊆ U, RayPiecewiseSyndetic T → orbitRelationIdeal coeff rows T = J) →
    (∀ Q, RaySaturatedRelation q α J Q → Q ∈ I) →
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      ∃ (P : Fin (d+1) → rayAuxiliaryBidegreeSpace L (Y × Y) Z (Fintype.card (Y × Y) * d) H)
        (j : Fin (d+1)), (∀ i, i < j → P i = 0) ∧
        RayPiecewiseSyndetic {t ∈ W | eval₂Hom (eval₂Hom (embed.comp ι) (point t)) (rows t) (P j).val ≠ 0} ∧
        rayAuxiliaryQuotientMap (rayAuxiliaryGaugeIdeal (B.map ι) I)
          (commAlgEquiv K Z (Y × Y) (rayAuxiliaryTruncate (a * H) (MvPowerSeries.map (MvPolynomial.map ι) F)
            (fun i => rayAuxiliaryPolynomialSeries (changeField (P i).val)))) = 0 := by
  dsimp only
  intro stable sat
  let J := rayAuxiliaryRestrictIdeal ι I
  obtain ⟨H₀, aux⟩ := rayAuxiliary_exists_of_gauge B D hBD hDB J
    (rayAuxiliaryRestrictIdeal_proper ι I proper) a d ha hd budget F linear
  refine ⟨H₀, fun H hH => ?_⟩
  obtain ⟨P, hn, outside, cutoff⟩ := aux H hH
  obtain ⟨j, hj, least⟩ := rayAuxiliary_firstCoefficient P hn
  refine ⟨P, j, least, ?_, ?_⟩
  · have witness := rayAuxiliaryOrbitPolynomial_nonvanishing q α k rows hW sub
      (MvPolynomial.map (MvPolynomial.map ι) (P j).val) stable (by
        intro member
        apply hj (outside j _)
        apply (rayAuxiliaryRestrictIdeal_evaluation ι I _).2
        exact Ideal.Quotient.eq_zero_iff_mem.2 (sat _ member))
    have evaluation (t : ℕ) :
        eval₂Hom (eval₂Hom embed (rayBlockOrbitPoint q α (k t))) (rows t)
          (MvPolynomial.map (MvPolynomial.map ι) (P j).val) =
        eval₂Hom (eval₂Hom (embed.comp ι) (rayBlockOrbitPoint q α (k t))) (rows t) (P j).val := by
      rw [eval₂Hom_map_hom]
      have equal : (eval₂Hom embed (rayBlockOrbitPoint q α (k t))).comp (MvPolynomial.map ι) =
          eval₂Hom (embed.comp ι) (rayBlockOrbitPoint q α (k t)) := by
        apply MvPolynomial.ringHom_ext <;> simp [RingHom.comp_apply]
      rw [equal]
    simpa only [evaluation] using witness
  · rw [show J = _ from rfl, rayAuxiliaryRestrictIdeal_normalize] at cutoff
    have mapped := (rayAuxiliaryRestrictIdeal_evaluation ι (rayAuxiliaryGaugeIdeal (B.map ι) I) _).1 cutoff
    rw [rayAuxiliaryFlip_map, rayAuxiliaryTruncate_map] at mapped
    simpa only [rayAuxiliaryPolynomialSeries_map] using mapped

end ArticleI.Manuscript
