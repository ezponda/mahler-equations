import RayCertifiedTrajectory
import RayAuxiliaryMonomialHeight

/-! The regular orbit used for analytic transport and the matrices
over a fixed number field have the same specialization. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

private theorem unit_blockDiagonal {I : Type} [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (B : ∀ i, Matrix (U i) (U i) ℂ) (hB : ∀ i, IsUnit (B i)) :
    IsUnit (Matrix.blockDiagonal' B) := by
  choose v hv using hB
  let V : (∀ i, Matrix (U i) (U i) ℂ)ˣ :=
    ⟨fun i => (v i : Matrix (U i) (U i) ℂ), fun i => ((v i)⁻¹ : (Matrix (U i) (U i) ℂ)ˣ),
      funext fun i => (v i).val_inv, funext fun i => (v i).inv_val⟩
  have vB : ↑V = B := funext hv
  exact (show IsUnit B from ⟨V, vB⟩).map (Matrix.blockDiagonal'RingHom U ℂ)

theorem rayCertifiedReciprocalCocycles {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (b : ℕ) (hb : 2 ≤ b)
    (x R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K)
    (unit : ∀ i, Function.Bijective (A i).mulVec) (conv : ∀ i j, Converges (x i j))
    (rat : ∀ i j, rationalCoefficients (x i j)) (rhs : ∀ i j, AllowedRHS (R i j))
    (eqs : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l)) :
    let α : K := 1/(b:K)
    let U (i : I) := Option (J i)
    let ev (s : I → ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) s
    ∃ (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α)) (y : ∀ i, ℕ → U i → ℂ),
      (∀ i t, y i t none = 1) ∧
      (∀ i t, Values (x i) (α^(q i ^ t)) (fun j => y i t (some j))) ∧
      (∀ i s n, y i (s i) = ((M i n).map (ev s)).mulVec (y i (s i+n))) ∧
      (∀ i, M i 0 = 1) ∧
      (∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
        rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e) ∧
      (∀ k, (rayEvaluatedBlockTrajectory M k).det ≠ 0) ∧
      (∃ (B : ∀ i, Matrix (U i) (U i) (RayOrbitRing q α)) (r : ∀ i, ℕ → J i → K),
        (∀ i, M i = rayRegularOrbitIterate q α i (B i)) ∧
        (∀ i t j, HasSum (term (R i j) (embed (α^(q i^t)))) (embed (r i t j))) ∧
        ∀ i s, (B i).map (ev s) = (homogeneousRayMatrix (A i) (r i (s i))).map embed) ∧
      ∃ (F : IntermediateField ℚ K) (_ : FiniteDimensional ℚ F)
        (P : (I → ℕ) → Matrix (Sigma U) (Sigma U) F) (Q : ℝ) (clear : (I → ℕ) → F),
        (∀ k, (P k).map (embed.comp F.subtype) = rayEvaluatedBlockTrajectory M k) ∧
        (∀ k, RayWeightPreserving (rayBlockWeight (J := U)) (P k)) ∧ 1 ≤ Q ∧
        ∀ k, clear k ≠ 0 ∧ IsIntegral ℤ (clear k) ∧
          (∀ u v, IsIntegral ℤ (clear k * P k u v)) ∧
          ∀ T : ℕ, (∀ i, q i ^ k i ≤ T) →
            ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (clear k)‖ ≤ Q^T ∧
              ∀ u v, ‖σ (clear k * P k u v)‖ ≤ Q^T := by
  dsimp only
  let α : K := 1/(b:K)
  choose B y L finite M_L C clear ones values step units coord forcing agrees hC bounds using fun i =>
    rayReciprocalBlockCocycleHeight q hq i b hb (x i) (R i) (A i)
      (unit i) (conv i) (rat i) (rhs i) (eqs i)
  choose r totals evaluate using forcing
  let M i := rayRegularOrbitIterate q α i (B i)
  refine ⟨M, y, ones, values, ?_, fun _ => rfl, ?_, ?_,
    ⟨B, r, fun _ => rfl, totals, evaluate⟩, ?_⟩
  · intro i s n
    exact rayRegularOrbitIterate_value q α i (B i) (y i) (step i) s n
  · intro s d e
    unfold rayEvaluatedBlockMatrix
    rw [← Matrix.blockDiagonal'_mul]
    congr 1
    funext i
    exact rayRegularOrbitIterate_add_eval q α i (B i) (coord i) (d i) (e i) s (s+d) rfl
  · intro k
    have invertible := unit_blockDiagonal _ fun i =>
      rayRegularOrbitIterate_isUnit q α i (B i) (units i) 0 (k i)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp invertible).ne_zero
  · exact rayEvaluatedBlockTrajectory_height M L finite M_L C clear hC agrees bounds

/-- The arithmetic monomial action equals the action induced by the
exact specialized block matrices of the regular cocycle. -/
theorem rayCertifiedMonomialHeight {I : Type} [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] {q : I → ℕ} {α : K}
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (F : IntermediateField ℚ K)
    (P : (I → ℕ) → Matrix (Sigma U) (Sigma U) F) (C : ℝ) (D : (I → ℕ) → F)
    (same : ∀ k, (P k).map (embed.comp F.subtype) = rayEvaluatedBlockTrajectory M k)
    (preserve : ∀ k, RayWeightPreserving (rayBlockWeight (J := U)) (P k))
    (hC : 1 ≤ C)
    (bounds : ∀ k, D k ≠ 0 ∧ IsIntegral ℤ (D k) ∧
      (∀ u v, IsIntegral ℤ (D k * P k u v)) ∧
      ∀ T : ℕ, (∀ i, q i ^ k i ≤ T) →
        ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (D k)‖ ≤ C^T ∧
          ∀ u v, ‖σ (D k * P k u v)‖ ≤ C^T)
    (d : I → ℕ) :
    let w := rayBlockWeight (J := U)
    let G := RayGradeMonomials w d
    letI : Fintype G := @Fintype.ofFinite G (rayBlockGrade_finite d)
    letI : DecidableEq G := Classical.decEq G
    ∃ (N : (I → ℕ) → Matrix G G F) (H : ℕ) (B : ℝ),
      (∀ k, (N k).map (embed.comp F.subtype) =
        rayMonomialMatrix w d (rayEvaluatedBlockTrajectory M k)
          (rayBlockDiagonal_preservesDegree fun i =>
            (M i (k i)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))) ∧ 1 ≤ B ∧
      ∀ k, D k ^ H ≠ 0 ∧ IsIntegral ℤ (D k ^ H) ∧
        (∀ u v, IsIntegral ℤ (D k ^ H * N k u v)) ∧
        ∀ T : ℕ, (∀ i, q i ^ k i ≤ T) →
          ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (D k ^ H)‖ ≤ (C^T)^H ∧
            ∀ u v, ‖σ (D k ^ H * N k u v)‖ ≤ B*(C^T)^H := by
  classical
  let w := rayBlockWeight (J := U)
  let G := RayGradeMonomials w d
  let : Fintype G := @Fintype.ofFinite G (rayBlockGrade_finite d)
  let : DecidableEq G := Classical.decEq G
  let N (k : I → ℕ) := rayMonomialMatrix w d (P k) (preserve k)
  let degree (a : G) := a.val.sum (fun _ n => n)
  let H := Finset.univ.sup degree
  have within (a : G) : degree a ≤ H := Finset.le_sup (Finset.mem_univ a)
  obtain ⟨B, hB, height⟩ := rayMonomialMatrix_height (L := F) w d H within
  refine ⟨N, H, B, ?_, hB, ?_⟩
  · intro k
    have mapped := rayMonomialMatrix_map w d (P k) (preserve k) (embed.comp F.subtype)
    have congrMatrix (X Y : Matrix (Sigma U) (Sigma U) ℂ)
        (hx : RayWeightPreserving w X) (hy : RayWeightPreserving w Y) (eq : X = Y) :
        rayMonomialMatrix w d X hx = rayMonomialMatrix w d Y hy := by
      subst Y
      rfl
    exact mapped.trans (congrMatrix _ _ _ _ (same k))
  · intro k
    obtain ⟨nz, integral, scaled, bound⟩ := bounds k
    have result := height (P k) (preserve k) (D k) integral scaled
    refine ⟨pow_ne_zero _ nz, integral.pow _, result.1, fun T common σ => ?_⟩
    obtain ⟨clear, cleared⟩ := bound T common σ
    constructor
    · rw [map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) clear _
    · exact result.2 σ.toRingHom (C^T) (pow_nonneg (zero_le_one.trans hC) _) clear cleared

end ArticleI.Manuscript
