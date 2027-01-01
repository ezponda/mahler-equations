import RayAuxiliaryGermAnalytic
import RayWeightInverse

/-! Pull back the vanished normalized form to the prescribed
reciprocal point. The lifted scalar relation has the original row
as its specialization. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem rayAnalyticCompanionStep_isUnit {J : Type} [Fintype J] [DecidableEq J]
    (R : J → Series) (A : Matrix J J K) (unit : Function.Bijective A.mulVec) (z : ℂ) :
    IsUnit (rayAnalyticCompanionStep R A z) := by
  have inherited : IsUnit (A.map embed) :=
    ((Matrix.mulVec_surjective_iff_isUnit).mp unit.2).map embed.mapMatrix
  have enough := (Matrix.mulVec_surjective_iff_isUnit).mpr inherited
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  obtain ⟨f, eq⟩ := enough (fun j => y (some j) - rayAnalyticSum (R j) z * y none)
  refine ⟨fun j => j.elim (y none) f, ?_⟩
  funext j
  cases j with
  | none => simp [rayAnalyticCompanionStep, Matrix.mulVec, dotProduct, Fintype.sum_option]
  | some i =>
    have val := congrFun eq i
    change (A.map embed).mulVec f i = _ at val
    have read :
        (rayAnalyticCompanionStep R A z).mulVec (fun j => j.elim (y none) f) (some i) =
          rayAnalyticSum (R i) z * y none + (A.map embed).mulVec f i := by
      simp [rayAnalyticCompanionStep, Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.map_apply]
    rw [read, val]
    ring

theorem rayAnalyticBlockMatrix_isUnit {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K)
    (unit : ∀ i, Function.Bijective (A i).mulVec) (z : I → ℂ) (d : I → ℕ) :
    IsUnit (rayAnalyticBlockMatrix q R A z d) := by
  have block (i : I) (n : ℕ) : IsUnit (rayAnalyticCompanionIterate (q i) (R i) (A i) (z i) n) := by
    induction n with
    | zero => exact isUnit_one
    | succ n ih =>
      exact ih.mul (rayAnalyticCompanionStep_isUnit (R i) (A i) (unit i) (z i ^ (q i^n)))
  choose u h using fun i => block i (d i)
  let U := fun i => Option (J i)
  let V : (∀ i, Matrix (U i) (U i) ℂ)ˣ :=
    ⟨fun i => (u i : Matrix (U i) (U i) ℂ), fun i => ↑((u i)⁻¹),
      funext fun i => (u i).val_inv, funext fun i => (u i).inv_val⟩
  exact (show IsUnit (fun i => rayAnalyticCompanionIterate (q i) (R i) (A i) (z i) (d i)) from
    ⟨V, funext h⟩).map (Matrix.blockDiagonal'RingHom U ℂ)

theorem rayMonomialMatrix_isUnit {R S W : Type} [CommRing R] [Fintype S] [DecidableEq S]
    [AddCommMonoid W] (w : S → W) (d : W)
    [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (B : Matrix S S R) (wt : RayWeightPreserving w B) (unit : IsUnit B) :
    IsUnit (rayMonomialMatrix w d B wt) := by
  obtain ⟨u, rfl⟩ := unit
  let V : Matrix S S R := ↑(u⁻¹ : (Matrix S S R)ˣ)
  let wi := wt.inverse u.val_inv u.inv_val
  have same {B D : Matrix S S R} (h : B = D)
      (wb : RayWeightPreserving w B) (wd : RayWeightPreserving w D) :
      rayMonomialMatrix w d B wb = rayMonomialMatrix w d D wd := by subst D; rfl
  have wone : RayWeightPreserving w (1 : Matrix S S R) := u.val_inv ▸ wt.mul wi
  exact IsUnit.of_mul_eq_one (rayMonomialMatrix w d V wi) <|
    (rayMonomialMatrix_mul w d (u : Matrix S S R) V wt wi).symm.trans
      ((same u.val_inv _ wone).trans (rayMonomialMatrix_one w d wone))

theorem rayNormalizedForm_pullback {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (x R : ∀ i, J i → Series)
    (A : ∀ i, Matrix (J i) (J i) K) (unit : ∀ i, Function.Bijective (A i).mulVec)
    (conv : ∀ i j, Converges (x i j)) (convR : ∀ i j, Converges (R i j))
    (eqs : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l))
    (α : K) (disc : InDisc α) (s d : I → ℕ) :
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let ξ := rayBlockOrbitPoint q α s
    let z₀ := rayBlockOrbitPoint q α 0
    let B (z : I → ℂ) := rayAnalyticBlockMatrix q R A z s
    let R₀ (z : I → ℂ) := rayMonomialMatrix w d (B z) (rayAnalyticBlockMatrix_weight q R A z s)
    ∀ (τ : L → K) (N : (I → ℂ) → Matrix L L ℂ),
      N ξ = R₀ z₀ →
      (∀ᶠ z in 𝓝 ξ, rayAuxiliaryForm (embed ∘ τ) (N z) (rayAnalyticBlockMonomials x z d) = 0) →
      let P (z : I → ℂ) := N (rayCoordinateAdvance q s z) * (R₀ z)⁻¹
      P z₀ = 1 ∧ ∀ᶠ z in 𝓝 z₀,
        rayAuxiliaryForm (embed ∘ τ) (P z) (rayAnalyticBlockMonomials x z d) = 0 := by
  dsimp only
  intro τ N normal vanished
  let w := rayBlockWeight (J := fun i => Option (J i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  let z₀ := rayBlockOrbitPoint q α 0
  let R₀ (z : I → ℂ) := rayMonomialMatrix w d (rayAnalyticBlockMatrix q R A z s)
    (rayAnalyticBlockMatrix_weight q R A z s)
  have matrixUnit (z : I → ℂ) : IsUnit (R₀ z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (rayMonomialMatrix_isUnit w d _ _
      (rayAnalyticBlockMatrix_isUnit q R A unit z s))
  have point : rayCoordinateAdvance q s z₀ = rayBlockOrbitPoint q α s := by
    rw [show z₀ = rayBlockOrbitPoint q α 0 from rfl, rayCoordinateAdvance_point, zero_add]
  have tend : Tendsto (rayCoordinateAdvance q s) (𝓝 z₀) (𝓝 (rayBlockOrbitPoint q α s)) := by
    rw [← point]
    exact (rayCoordinateAdvance_continuous q s).continuousAt
  have sufficientlyClose : ∀ᶠ z in 𝓝 z₀, ∀ i, ‖z i‖ < 1 :=
    eventually_all.2 fun i => (continuous_apply i).continuousAt.norm.eventually_lt continuousAt_const
      (rayOrbitPoint_inside q 0 α disc hq i)
  constructor
  · rw [point, normal]
    exact Matrix.mul_nonsing_inv _ (matrixUnit z₀)
  · filter_upwards [tend.eventually vanished, sufficientlyClose] with z zero bounds
    have identity := rayAnalyticMonomialEquation q hq x R A conv convR eqs z bounds s d
    change rayAnalyticBlockMonomials x z d =
      (R₀ z).mulVec (rayAnalyticBlockMonomials x (rayCoordinateAdvance q s z) d) at identity
    change rayAuxiliaryForm (embed ∘ τ) (N (rayCoordinateAdvance q s z) * (R₀ z)⁻¹)
      (rayAnalyticBlockMonomials x z d) = 0
    rw [identity, rayAuxiliaryForm, Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul _ (matrixUnit z), mul_one]
    exact zero

end ArticleI.Manuscript
