import RayAuxiliaryEvaluationNaturality
import RayAuxiliaryOrbitOverField

/-! Choose the Taylor slope and degrees in their required order.
The auxiliary used in the upper estimate is the same nonzero
polynomial evaluated for the arithmetic lower estimate. -/
namespace ArticleI.Manuscript

open MvPolynomial Filter
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem rayAuxiliary_integerClearing {L Y Z : Type} [Field L] [NumberField L]
    (P : MvPolynomial Y (MvPolynomial Z L)) :
    ∃ c : L, c ≠ 0 ∧ ∀ u v, IsIntegral ℤ (c * (P.coeff u).coeff v) := by
  classical
  let _ : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  let _ : Algebra.IsAlgebraic ℤ L := Algebra.IsAlgebraic.trans ℤ ℚ L
  let entries := P.support.biUnion (fun u => (P.coeff u).support.image (P.coeff u).coeff)
  obtain ⟨c, cn, clear⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ entries
  refine ⟨algebraMap ℤ L c, ?_, ?_⟩
  · change (c : L) ≠ 0
    exact_mod_cast cn
  intro u v
  by_cases hu : u ∈ P.support
  · by_cases hv : v ∈ (P.coeff u).support
    · have h := clear ((P.coeff u).coeff v) (Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩)
      simpa only [Algebra.smul_def] using h
    · simp [notMem_support_iff.mp hv, isIntegral_zero]
  · simp [notMem_support_iff.mp hu, isIntegral_zero]

private theorem rayPiecewiseSyndetic_frequent {W : Set ℕ} (h : RayPiecewiseSyndetic W) :
    ∀ N : ℕ, ∃ t ≥ N, t ∈ W := by
  intro N
  obtain ⟨B, levels⟩ := h.tail N
  obtain ⟨a, span⟩ := levels 0
  obtain ⟨t, ⟨ht, htN⟩, _, _⟩ := span a le_rfl (by simp)
  exact ⟨t, htN, ht⟩

/-- The arithmetic data are fixed at the start. Any uniform Cauchy
estimate on the actual normalized remainder with a positive rate
then contradicts nonvanishing of the first auxiliary coefficient. -/
theorem rayAuxiliaryFixedField_contradiction {L Z Y : Type} [Field L] [NumberField L]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (ι : L →+* K) (σ : L →ₐ[ℚ] ℂ) (embedAgree : σ.toRingHom = embed.comp ι)
    (b : ℕ) (hb : 2 ≤ b) (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (e : ℕ)
    (q : Z → ℕ) (hq : ∀ i, 2 ≤ q i) (k : Z → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (gain : ℝ) (positive : 0 < gain) (x : ℕ → Y × Y → L) (D : ℕ → L)
    (heights : ∀ t, D t ≠ 0 ∧ IsIntegral ℤ (D t) ∧ (∀ i, IsIntegral ℤ (D t * x t i)))
    (conjugates : ∀ t T : ℕ, (∀ i, q i ^ k i t ≤ T) →
      ∀ σ' : L →ₐ[ℚ] ℂ, ‖σ' (D t)‖ ≤ B*(A^T)^e ∧ ∀ i, ‖σ' (D t * x t i)‖ ≤ B*(A^T)^e)
    {U W : Set ℕ} (hW : RayPiecewiseSyndetic W) (sub : W ⊆ U)
    (I : RayAuxiliaryIdeal K (Y × Y) Z)
    (proper : (1 : MvPolynomial (Y × Y) (RayAuxiliaryField K Z)) ∉ I)
    (g inv : Matrix Y Y L) (hgi : g*inv = 1) (hig : inv*g = 1)
    (F : MvPowerSeries Z (MvPolynomial (Y × Y) L))
    (linear : ∀ u, (MvPowerSeries.coeff u F).totalDegree ≤ 1) :
    let α : K := 1/(b:K)
    let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (fun i => k i t)
    let rows (t : ℕ) (j : Y × Y) := σ (x t j)
    let J := orbitRelationIdeal coeff rows U
    let changeField := MvPolynomial.map (MvPolynomial.map ι) (σ := Y × Y)
    (∀ T ⊆ U, RayPiecewiseSyndetic T → orbitRelationIdeal coeff rows T = J) →
    (∀ Q, RaySaturatedRelation q α J Q → Q ∈ I) →
    (∀ a d H : ℕ,
      ∀ P : Fin (d+1) → rayAuxiliaryBidegreeSpace L (Y × Y) Z (Fintype.card (Y × Y)*d) H,
      ∀ j : Fin (d+1), (∀ i, i < j → P i = 0) →
      rayAuxiliaryQuotientMap (rayAuxiliaryGaugeIdeal (g.map ι) I)
        (commAlgEquiv K Z (Y × Y) (rayAuxiliaryTruncate (a * H) (MvPowerSeries.map (MvPolynomial.map ι) F)
          (fun i => rayAuxiliaryPolynomialSeries (changeField (P i).val)))) = 0 →
      ∃ constant growth slope : ℝ, 0 ≤ constant ∧
        ∀ᶠ t : ℕ in atTop, t ∈ W →
          ‖eval₂ (eval₂Hom σ.toRingHom (fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t))) (rows t) (P j).val‖ ≤
            constant * Real.exp (growth * (t + 1) + slope - gain * (a*H : ℕ) * Real.exp t)) →
    False := by
  dsimp only
  intro stable sat analytic
  obtain ⟨a, ha, exclude⟩ := rayReciprocalOrbitAuxiliary_exclude (L := L) (Y := Y × Y)
    b hb A B hA hB e q hq k E error gain positive
  let d := (2 * Fintype.card (Y × Y) + 1) ^ Fintype.card (Y × Y) *
    (2 * a * Fintype.card Z) ^ Fintype.card Z + 1
  have hd : 0 < d := Nat.zero_lt_succ _
  have small : (2 * Fintype.card (Y × Y) + 1) ^ Fintype.card (Y × Y) *
      (2 * a * Fintype.card Z) ^ Fintype.card Z < d + 1 := by dsimp [d]; omega
  let α : K := 1/(b:K)
  let rows (t : ℕ) (j : Y × Y) := σ (x t j)
  obtain ⟨H₀, witness⟩ := rayAuxiliary_existsOnOrbit_over ι q α (fun t i => k i t) rows hW sub
    I proper g inv hgi hig a d ha hd small F linear stable sat
  let m := Fintype.card (Y × Y)*d
  let H := max H₀ (m+1)
  have Hlarge : 0 < H := (Nat.zero_lt_succ _).trans_le (le_max_right _ _)
  have mH : m ≤ H := (Nat.le_succ _).trans (le_max_right _ _)
  obtain ⟨P, j, least, frequent, cutoff⟩ := witness H (le_max_left _ _)
  obtain ⟨C, growth, slope, hC, upper⟩ := analytic a d H P j least cutoff
  obtain ⟨c, cn, clear⟩ := rayAuxiliary_integerClearing (P j).val
  obtain ⟨matrix, orbit⟩ := (mem_rayAuxiliaryBidegreeSpace _).1 (P j).property
  apply exclude (P j).val c cn m H Hlarge mH matrix orbit clear x D heights conjugates
    σ W C slope growth hC _ upper
  intro N
  obtain ⟨t, htN, ht, nonzero⟩ := rayPiecewiseSyndetic_frequent frequent N
  refine ⟨t, htN, ht, ?_⟩
  have point : rayBlockOrbitPoint q α (fun i => k i t) =
      fun i => (b : ℂ)⁻¹ ^ (q i ^ k i t) := by
    funext i
    change embed ((1/(b:K)) ^ (q i ^ k i t)) = _
    rw [one_div, map_pow, map_inv₀, map_natCast]
  dsimp only [rows] at nonzero
  simpa only [point, ← embedAgree, coe_eval₂Hom] using nonzero

end ArticleI.Manuscript
