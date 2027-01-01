import RayAuxiliaryFirstCoefficient
import RayAuxiliarySeriesEvaluation
import RayAuxiliaryFixedNumberField

/-! Rational coefficient series and the fixed relation coefficients
give the actual formal auxiliary over the arithmetic number field. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

theorem rayFormalAuxiliaryForm_map {F E Z J : Type} [Field F] [Field E] [Fintype J]
    (e : F →+* E) (τ : J → F) (g : J → MvPowerSeries Z F) :
    MvPowerSeries.map (MvPolynomial.map e) (rayFormalAuxiliaryForm τ g) =
      rayFormalAuxiliaryForm (e ∘ τ) (fun j => MvPowerSeries.map e (g j)) := by
  apply MvPowerSeries.ext
  intro a
  rw [MvPowerSeries.coeff_map, rayFormalAuxiliaryForm_coeff, rayFormalAuxiliaryForm_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [MvPowerSeries.coeff_map, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

theorem rayCoordinateSeries_rationalLift {Z : Type} (L : IntermediateField ℚ K)
    (i : Z) (f : Series) (rat : rationalCoefficients f) :
    ∃ V : MvPowerSeries Z L, MvPowerSeries.map L.subtype V = rayCoordinateSeries i f := by
  classical
  choose v equality using rat
  let V : MvPowerSeries Z L := fun a =>
    if Finsupp.single i (a i) = a then algebraMap ℚ L (v (a i)) else 0
  refine ⟨V, ?_⟩
  apply MvPowerSeries.ext
  intro a
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  change L.subtype (V a) =
    (if Finsupp.single i (a i) = a then PowerSeries.coeff (a i) f else 0)
  change L.subtype (if Finsupp.single i (a i) = a then algebraMap ℚ L (v (a i)) else 0) = _
  split_ifs with h
  · exact (equality (a i)).symm
  · exact map_zero _

theorem rayFormalMonomialAuxiliary_overField {Z I J : Type} [Fintype J]
    (L : IntermediateField ℚ K) (coord : I → Z) (x : I → Series)
    (rat : ∀ i, rationalCoefficients (x i)) (mon : J → I →₀ ℕ)
    (τ : J → L) :
    let g (j : J) := ∏ i ∈ (mon j).support, (rayCoordinateSeries (coord i) (x i))^mon j i
    ∃ F : MvPowerSeries Z (MvPolynomial (J × J) L),
      (∀ a, (MvPowerSeries.coeff a F).totalDegree ≤ 1) ∧
      MvPowerSeries.map (MvPolynomial.map L.subtype) F = rayFormalAuxiliaryForm (L.subtype ∘ τ) g := by
  classical
  dsimp only
  choose V equals using fun i => rayCoordinateSeries_rationalLift L (coord i) (x i) (rat i)
  let g (j : J) := ∏ i ∈ (mon j).support, (V i)^mon j i
  refine ⟨rayFormalAuxiliaryForm τ g, rayFormalAuxiliaryForm_degree τ g, ?_⟩
  rw [rayFormalAuxiliaryForm_map L.subtype τ g]
  congr 1
  funext j
  dsimp only [g]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, equals i]

end ArticleI.Manuscript
