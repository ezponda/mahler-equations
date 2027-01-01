import RayAuxiliaryFirstCoefficient
import RayAuxiliaryOrbitValues

/-! The auxiliary coefficient used in the arithmetic lower bound
is chosen from the same tuple whose Taylor section vanishes. -/

namespace ArticleI.Manuscript

open MvPolynomial

set_option autoImplicit false

theorem rayAuxiliary_existsOnOrbit {Z Y : Type}
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (q : Z → ℕ) (α : K) (k : ℕ → Z → ℕ) (rows : ℕ → Y × Y → ℂ)
    {U W : Set ℕ} (hW : RayPiecewiseSyndetic W) (sub : W ⊆ U)
    (I : RayAuxiliaryIdeal K (Y × Y) Z)
    (proper : (1 : MvPolynomial (Y × Y) (RayAuxiliaryField K Z)) ∉ I)
    (B D : Matrix Y Y K) (hBD : B*D = 1) (hDB : D*B = 1)
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (budget : (2 * Fintype.card (Y × Y) + 1) ^ Fintype.card (Y × Y) *
      (2 * a * Fintype.card Z) ^ Fintype.card Z < d + 1)
    (F : MvPowerSeries Z (MvPolynomial (Y × Y) K))
    (linear : ∀ u, (MvPowerSeries.coeff u F).totalDegree ≤ 1) :
    let point (t : ℕ) := rayBlockOrbitPoint q α (k t)
    let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
    let L := orbitRelationIdeal coeff rows U
    (∀ T ⊆ U, RayPiecewiseSyndetic T → orbitRelationIdeal coeff rows T = L) →
    (∀ Q, RaySaturatedRelation q α L Q → Q ∈ I) →
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      ∃ (P : Fin (d+1) → rayAuxiliaryBidegreeSpace K (Y × Y) Z (Fintype.card (Y × Y) * d) H)
        (j : Fin (d+1)), (∀ i, i < j → P i = 0) ∧
        RayPiecewiseSyndetic {t ∈ W | eval₂Hom (eval₂Hom embed (point t)) (rows t) (P j).val ≠ 0} ∧
        rayAuxiliaryQuotientMap (rayAuxiliaryGaugeIdeal B I)
          (commAlgEquiv K Z (Y × Y) (rayAuxiliaryTruncate (a * H) F
            (fun i => rayAuxiliaryPolynomialSeries (P i).val))) = 0 := by
  dsimp only
  intro stable sat
  obtain ⟨H₀, aux⟩ := rayAuxiliary_exists_of_gauge B D hBD hDB I proper a d ha hd budget F linear
  refine ⟨H₀, fun H hH => ?_⟩
  obtain ⟨P, hn, outside, zero⟩ := aux H hH
  obtain ⟨j, hj, least⟩ := rayAuxiliary_firstCoefficient P hn
  refine ⟨P, j, least, ?_, zero⟩
  apply rayAuxiliaryOrbitPolynomial_nonvanishing q α k rows hW sub _ stable
  intro member
  apply hj (outside j _)
  exact Ideal.Quotient.eq_zero_iff_mem.2 (sat _ member)

end ArticleI.Manuscript
