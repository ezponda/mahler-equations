import RayOrbitCocycle
import RayCompanionPresentation
import RayAuxiliaryReciprocalStep

/-! Arithmetic bounds attached to the rational cocycle used to
construct the stable orbit ideal. -/
namespace ArticleI.Manuscript

open Polynomial
open scoped BigOperators

set_option autoImplicit false

theorem rayReciprocalBlockCocycleHeight {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (i : I) (b : ℕ) (hb : 2 ≤ b)
    (x R : J → Series) (A : Matrix J J K)
    (unit : Function.Bijective A.mulVec)
    (conv : ∀ j, Converges (x j)) (rat : ∀ j, rationalCoefficients (x j))
    (rhs : ∀ j, AllowedRHS (R j))
    (eqs : ∀ j, x j = R j + ∑ l, A j l • V (q i) (x l)) :
    let α : K := 1/(b:K)
    let ev (s : I → ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) s
    ∃ (B : Matrix (Option J) (Option J) (RayOrbitRing q α)) (y : ℕ → Option J → ℂ)
      (L : IntermediateField ℚ K) (_ : FiniteDimensional ℚ L)
      (N : ℕ → Matrix (Option J) (Option J) L) (C : ℝ) (clear : ℕ → L),
      (∀ t, y t none = 1) ∧
      (∀ t, Values x (α^(q i ^ t)) (fun j => y t (some j))) ∧
      (∀ s, y (s i) = (B.map (ev s)).mulVec (y (s i+1))) ∧
      (∀ s, IsUnit (B.map (ev s))) ∧
      (∀ s t, s i = t i → B.map (ev s) = B.map (ev t)) ∧
      (∃ r : ℕ → J → K,
        (∀ t j, HasSum (term (R j) (embed (α^(q i^t)))) (embed (r t j))) ∧
        ∀ s, B.map (ev s) = (homogeneousRayMatrix A (r (s i))).map embed) ∧
      (∀ t, (N t).map (embed.comp L.subtype) =
        (rayRegularOrbitIterate q α i B t).map (ev 0)) ∧
      1 ≤ C ∧ ∀ t, clear t ≠ 0 ∧ IsIntegral ℤ (clear t) ∧
        (∀ u v, IsIntegral ℤ (clear t * N t u v)) ∧
        ∀ σ : L →ₐ[ℚ] ℂ, ‖σ (clear t)‖ ≤ C^(q i ^ t) ∧
          ∀ u v, ‖σ (clear t * N t u v)‖ ≤ C^(q i ^ t) := by
  classical
  dsimp only
  let α : K := 1/(b:K)
  let ev (s : I → ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) s
  have inside : InDisc α := reciprocalDisc hb
  obtain ⟨L, finite, β, N, D, vals, r, hβ, noPole, values, reg, read, step⟩ :=
    rayCompanionCommonDenominator (hq i) x R A unit conv rat rhs eqs α inside
  have : NumberField L := { to_finiteDimensional := finite }
  let η : L →+* K := L.subtype
  let e := embed.comp η
  let y (t : ℕ) (j : Option J) := j.elim (1 : ℂ) (vals t)
  let z (t : ℕ) : L := ((b^(q i ^ t) : ℕ) : L)⁻¹
  have point : η β = 1/(b:K) := hβ
  have orbit (t : ℕ) : z t = β^(q i ^ t) := by
    apply η.injective
    rw [map_pow, point]
    simp [z, one_div, inv_pow]
  let F (t : ℕ) : Matrix (Option J) (Option J) L :=
    fun u v => (N u v).eval (z t) / D.eval (z t)
  let M : ℕ → Matrix (Option J) (Option J) L :=
    Nat.rec 1 (fun t P => P * F t)
  choose r₀ read₀ using fun j => rayOrbitRegularForcing q hq α inside i (R j) (rhs j)
  let B : Matrix (Option J) (Option J) (RayOrbitRing q α)
    | none, none => 1
    | none, some _ => 0
    | some j, none => r₀ j
    | some j, some l => rayOrbitConstant q α (A j l)
  have size (t : ℕ) : ‖embed (α^(q i ^ t))‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) inside.2 (pow_ne_zero _ (by have := hq i; omega))
  have noPoleOrbit (t : ℕ) : D.eval (z t) ≠ 0 := by
    intro zero
    have wz : embed (α^(q i ^ t)) = e (z t) := by
      rw [orbit t]
      change _ = embed (η (β^(q i ^ t)))
      rw [map_pow η, point]
    exact noPole _ (size t) (by rw [wz, Polynomial.eval₂_hom, zero, map_zero])
  have forcing (s : I → ℕ) (j : J) : ev s (r₀ j) = embed (r (s i) j) := by
    obtain ⟨a, _, value, seriesSum⟩ := read₀ j s
    have total := ((rhsConverges (rhs j)) _ (size (s i))).of_norm.hasSum
    have actual := regularSum (reg (s i) j) total
    exact value.trans ((seriesSum.unique total).trans actual)
  have evaluate (s : I → ℕ) :
      B.map (ev s) = (homogeneousRayMatrix A (r (s i))).map embed := by
    ext j l
    cases j <;> cases l
    · change ev s 1 = embed 1
      simp
    · change ev s 0 = embed 0
      simp
    · exact forcing s _
    · exact rayOrbitConstant_value q α s _
  have compare (s : I → ℕ) : B.map (ev s) = (F (s i)).map e := by
    rw [evaluate s]
    ext u v
    change embed (homogeneousRayMatrix A (r (s i)) u v) = embed (η (F (s i) u v))
    change embed (homogeneousRayMatrix A (r (s i)) u v) =
      embed (L.subtype ((N u v).eval (z (s i)) / D.eval (z (s i))))
    rw [orbit, read]
  have coordinate (s t : I → ℕ) (same : s i = t i) :
      B.map (ev s) = B.map (ev t) := by rw [compare, compare, same]
  have equality (t : ℕ) :
      (M t).map e = (rayRegularOrbitIterate q α i B t).map (ev 0) := by
    induction t with
    | zero => simp [M, rayRegularOrbitIterate, Matrix.map_one, e]
    | succ t ih =>
      let s : I → ℕ := fun _ => t
      have append := rayRegularOrbitIterate_add_eval q α i B coordinate t 1 0 s (by simp [s])
      change ((M t * F t).map e) = _
      rw [Matrix.map_mul, ih, append]
      congr 1
      have one : rayRegularOrbitIterate q α i B 1 = B := by
        simp [rayRegularOrbitIterate, Matrix.map_one]
      rw [one, compare]
  let degrees (uv : Option J × Option J) := (N uv.1 uv.2).natDegree
  let H := max D.natDegree (Finset.univ.sup degrees)
  have numDegree (u v : Option J) : (N u v).natDegree ≤ H :=
    (Finset.le_sup (f := degrees) (Finset.mem_univ (u,v))).trans (le_max_right _ _)
  obtain ⟨C, hC, clear, bounds⟩ := rayReciprocalMatrixIterate_clear N D b (q i) H hb (hq i)
    numDegree (le_max_left _ _) M rfl noPoleOrbit (fun _ => rfl)
  have forcingSums (t : ℕ) (j : J) :
      HasSum (term (R j) (embed (α^(q i^t)))) (embed (r t j)) := by
    have total := ((rhsConverges (rhs j)) _ (size t)).of_norm.hasSum
    rwa [regularSum (reg t j) total] at total
  refine ⟨B, y, L, finite, M, C, clear, fun _ => rfl, values, ?_, ?_, coordinate,
    ⟨r, forcingSums, evaluate⟩, equality, hC, bounds⟩
  · intro s
    rw [evaluate s]
    funext j
    exact step (s i) j
  · intro s
    rw [evaluate s]
    exact ((Matrix.mulVec_surjective_iff_isUnit).mp
      (homogeneousRayMatrix_bijective A unit (r (s i))).2).map embed.mapMatrix

/-- Glue numerical height witnesses for the same block trajectory.
The equality specifies the matrix independently of the clearing. -/
theorem rayEvaluatedBlockTrajectory_height {I : Type} [Fintype I] [DecidableEq I]
    {U : I → Type} {q : I → ℕ} {α : K}
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (L : I → IntermediateField ℚ K) (finite : ∀ i, FiniteDimensional ℚ (L i))
    (N : ∀ i, ℕ → Matrix (U i) (U i) (L i)) (C : I → ℝ)
    (D : ∀ i, ℕ → L i) (hC : ∀ i, 1 ≤ C i)
    (same : ∀ i t, (N i t).map (embed.comp (L i).subtype) =
      (M i t).map (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))
    (bounds : ∀ i t, D i t ≠ 0 ∧ IsIntegral ℤ (D i t) ∧
      (∀ u v, IsIntegral ℤ (D i t * N i t u v)) ∧
      ∀ σ : L i →ₐ[ℚ] ℂ, ‖σ (D i t)‖ ≤ C i ^ (q i ^ t) ∧
        ∀ u v, ‖σ (D i t * N i t u v)‖ ≤ C i ^ (q i ^ t)) :
    ∃ (F : IntermediateField ℚ K) (_ : FiniteDimensional ℚ F)
      (P : (I → ℕ) → Matrix (Sigma U) (Sigma U) F) (Q : ℝ) (clear : (I → ℕ) → F),
      (∀ k, (P k).map (embed.comp F.subtype) = rayEvaluatedBlockTrajectory M k) ∧
      (∀ k, RayWeightPreserving (rayBlockWeight (J := U)) (P k)) ∧ 1 ≤ Q ∧
      ∀ k, clear k ≠ 0 ∧ IsIntegral ℤ (clear k) ∧
        (∀ u v, IsIntegral ℤ (clear k * P k u v)) ∧
        ∀ T : ℕ, (∀ i, q i ^ k i ≤ T) →
          ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (clear k)‖ ≤ Q^T ∧
            ∀ u v, ‖σ (clear k * P k u v)‖ ≤ Q^T := by
  classical
  let F : IntermediateField ℚ K := ⨆ i, L i
  have : ∀ i, FiniteDimensional ℚ (L i) := finite
  have ffin : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_iSup_of_finite
  let incl (i : I) : L i →ₐ[ℚ] F := IntermediateField.inclusion (le_iSup L i)
  let B (k : I → ℕ) (i : I) : Matrix (U i) (U i) F := (N i (k i)).map (incl i)
  let P (k : I → ℕ) := Matrix.blockDiagonal' (B k)
  let E (k : I → ℕ) (i : I) := incl i (D i (k i))
  let clear (k : I → ℕ) := ∏ i : I, E k i
  let Q : ℝ := ∏ i : I, C i
  have hQ : 1 ≤ Q := Finset.one_le_prod₀ fun i _ => hC i
  have factor (k : I → ℕ) (i : I) :
      clear k = E k i * ∏ j ∈ Finset.univ.erase i, E k j :=
    (Finset.mul_prod_erase Finset.univ (E k) (Finset.mem_univ i)).symm
  have eInt (k : I → ℕ) (i : I) : IsIntegral ℤ (E k i) :=
    (bounds i (k i)).2.1.map (incl i)
  have column (k : I → ℕ) (i : I) (j l : U i) :
      E k i * B k i j l = incl i (D i (k i) * N i (k i) j l) := by
    change incl i (D i (k i)) * incl i (N i (k i) j l) = _
    rw [map_mul]
  have entry (k : I → ℕ) {i j : I} (ne : i ≠ j) (u : U i) (v : U j) :
      P k ⟨i,u⟩ ⟨j,v⟩ = 0 :=
    Matrix.blockDiagonal'_apply_ne _ _ _ ne
  have exactMatch (k : I → ℕ) (i : I) (u v : U i) :
      P k ⟨i,u⟩ ⟨i,v⟩ = B k i u v := Matrix.blockDiagonal'_apply_eq _ _ _ _
  refine ⟨F, ffin, P, Q, clear, ?_, fun k => rayBlockDiagonal_preservesDegree (B k), hQ, ?_⟩
  · intro k
    unfold rayEvaluatedBlockTrajectory rayEvaluatedBlockMatrix
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases ij : i = j
    · subst j
      rw [Matrix.map_apply, exactMatch, Matrix.blockDiagonal'_apply_eq]
      exact congrFun (congrFun (same i (k i)) u) v
    · rw [Matrix.map_apply, entry k ij, map_zero, Matrix.blockDiagonal'_apply_ne _ _ _ ij]
  intro k
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (map_ne_zero (incl i)).mpr ((bounds i (k i)).1),
    IsIntegral.prod _ fun i _ => eInt k i, ?_, ?_⟩
  · intro ⟨i,u⟩ ⟨j,v⟩
    by_cases eq : i = j
    · subst j
      rw [exactMatch, factor k i, mul_right_comm, column]
      exact ((bounds i (k i)).2.2.1 u v |>.map (incl i)).mul
        (IsIntegral.prod _ fun l _ => eInt k l)
    · rw [entry k eq, mul_zero]
      exact isIntegral_zero
  · intro T common σ
    have eNorm (i : I) : ‖σ (E k i)‖ ≤ C i ^ T :=
      ((bounds i (k i)).2.2.2 (σ.comp (incl i))).1 |>.trans
        (pow_le_pow_right₀ (hC i) (common i))
    have clearedNorm (i : I) (u v : U i) :
        ‖σ (E k i * B k i u v)‖ ≤ C i ^ T := by
      rw [column]
      exact (((bounds i (k i)).2.2.2 (σ.comp (incl i))).2 u v).trans
        (pow_le_pow_right₀ (hC i) (common i))
    have prodNorm (s : Finset I) : ‖σ (∏ i ∈ s, E k i)‖ ≤ ∏ i ∈ s, C i ^ T := by
      rw [map_prod, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => eNorm i
    refine ⟨by simpa only [clear, Q, Finset.prod_pow] using prodNorm Finset.univ, ?_⟩
    intro ⟨i,u⟩ ⟨j,v⟩
    by_cases eq : i = j
    · subst j
      rw [exactMatch, factor k i, mul_right_comm, map_mul, norm_mul]
      refine (mul_le_mul (clearedNorm i u v) (prodNorm _) (norm_nonneg _)
        (pow_nonneg (zero_le_one.trans (hC i)) _)).trans_eq ?_
      calc
        _ = ∏ j : I, C j ^ T :=
          Finset.mul_prod_erase Finset.univ (fun j => C j ^ T) (Finset.mem_univ i)
        _ = Q^T := Finset.prod_pow Finset.univ T C
    · rw [entry k eq, mul_zero, map_zero, norm_zero]
      exact pow_nonneg (zero_le_one.trans hQ) _

end ArticleI.Manuscript
