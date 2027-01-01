import RayOrbitPullback
import RayReturnResidues

/-! Transport on one piecewise syndetic subsequence. A finite list
of recurring displacements controls every forward displacement in
one residue class of the lattice schedule. -/
namespace ArticleI.Manuscript
open scoped BigOperators

set_option autoImplicit false

private theorem rayOrbitIdeal_of_all_returns {I : Type} [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] {q : I → ℕ} {α : K}
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (law : ∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
      rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e)
    (k : ℕ → I → ℕ) {Z : Set ℕ} {d : I → ℕ} (frequent : d ∈ rayReturnDirections k Z) :
    let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
    let matrix (t : ℕ) (ij : Sigma U × Sigma U) := rayEvaluatedBlockTrajectory M (k t) ij.1 ij.2
    (∀ X ⊆ Z, RayPiecewiseSyndetic X → orbitRelationIdeal ev matrix X = orbitRelationIdeal ev matrix Z) →
    ∀ P : MvPolynomial (Sigma U × Sigma U) (RayOrbitRing q α),
      rayOrbitPullback (rayAdvanceRegular q d α) (rayRegularBlockMatrix M d) P ∈
        orbitRelationIdeal ev matrix Z ↔ P ∈ orbitRelationIdeal ev matrix Z := by
  let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
  let rows (t : ℕ) := rayEvaluatedBlockTrajectory M (k t)
  dsimp only
  intro stable
  obtain ⟨D, large⟩ := frequent
  let Y := rayReturnSet k Z d D
  have returns (t : Y) := t.property.2
  choose next inZ before after matching using returns
  have depth (t : Y) : k (next t) = k t + d := funext (matching t)
  have composition (t : Y) :
      rows (next t) = rows t * (rayRegularBlockMatrix M d).map (ev t) := by
    change rayEvaluatedBlockTrajectory M (k (next t)) =
      rayEvaluatedBlockTrajectory M (k t) *
        (rayRegularBlockMatrix M d).map (orbitRegularValue embed (rayBlockOrbitPoint q α) (k t))
    rw [depth t, rayRegularBlockMatrix_eval, rayEvaluatedBlockTrajectory, rayEvaluatedBlockTrajectory]
    simpa only [zero_add] using law 0 (k t) d
  exact rayOrbitPullback_recurrent q d α k (rayRegularBlockMatrix M d) rows
    (fun _ ht => ht.1) large next inZ D (fun t => ⟨before t, after t⟩) depth composition stable

set_option maxHeartbeats 1400000 in
/-- For one piecewise syndetic set of initial times, every forward
displacement preserves the relation ideal in both directions. -/
theorem rayCocycleIdeal_transport {I : Type} [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] {q : I → ℕ} {α : K}
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (atZero : ∀ i, M i 0 = 1)
    (law : ∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
      rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0)
    (θ : I → ℝ) (positive : ∀ i, 0 < θ i) (k : ℕ → I → ℕ) (E : ℕ)
    (mono : ∀ i, Monotone fun t => k t i)
    (error : ∀ t i, |(k t i : ℝ) - t * θ i| ≤ E)
    (lattice : ∀ a : I → ℚ, (∑ i, (a i : ℝ) * θ i) = 0 →
      ∀ t, (∑ i, a i * (k t i : ℚ)) = 0)
    {Z : Set ℕ} (large : RayPiecewiseSyndetic Z) :
    let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
    let rows (t : ℕ) (ij : Sigma U × Sigma U) := rayEvaluatedBlockTrajectory M (k t) ij.1 ij.2
    (∀ X ⊆ Z, RayPiecewiseSyndetic X → orbitRelationIdeal ev rows X = orbitRelationIdeal ev rows Z) →
    ∃ Z₁ ⊆ Z, RayPiecewiseSyndetic Z₁ ∧
      ∀ t ∈ Z₁, ∀ u ∈ Z₁, t ≤ u →
        ∀ P : MvPolynomial (Sigma U × Sigma U) (RayOrbitRing q α),
          rayOrbitPullback (rayAdvanceRegular q (k u-k t) α) (rayRegularBlockMatrix M (k u-k t)) P ∈
            orbitRelationIdeal ev rows Z ↔ P ∈ orbitRelationIdeal ev rows Z := by
  let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
  let rows (t : ℕ) (ij : Sigma U × Sigma U) := rayEvaluatedBlockTrajectory M (k t) ij.1 ij.2
  let L := orbitRelationIdeal ev rows Z
  let σ (d : I → ℕ) := rayOrbitPullback (rayAdvanceRegular q d α) (rayRegularBlockMatrix M d)
  dsimp only
  intro stable
  have σ0 : σ 0 = RingHom.id _ := by
    have B0 : rayRegularBlockMatrix M 0 = 1 := by
      unfold rayRegularBlockMatrix
      simp only [Pi.zero_apply, atZero]
      exact (Matrix.blockDiagonal'RingHom U (RayOrbitRing q α)).map_one
    unfold σ
    rw [rayAdvanceRegular_zero q α separates, B0, rayOrbitPullback_id]
  have σadd (d e : I → ℕ) : σ (d+e) = (σ d).comp (σ e) := by
    unfold σ
    rw [rayOrbitPullback_comp, rayAdvanceRegular_add q d e α separates,
      rayRegularBlockMatrix_add M law separates d e]
  let N : AddSubmonoid (I → ℕ) :=
    { carrier := {d | ∀ P, σ d P ∈ L ↔ P ∈ L}
      zero_mem' := fun P => by simp [σ0]
      add_mem' := by
        intro d e hd he P
        change (∀ P, σ d P ∈ L ↔ P ∈ L) at hd
        change (∀ P, σ e P ∈ L ↔ P ∈ L) at he
        change σ (d+e) P ∈ L ↔ P ∈ L
        rw [σadd, RingHom.comp_apply]
        exact (hd (σ e P)).trans (he P) }
  have recur (d : I → ℕ) (hd : d ∈ rayReturnDirections k Z) : d ∈ N :=
    rayOrbitIdeal_of_all_returns M law k hd stable
  obtain ⟨J, _, d, W, hd, subset, many, coset⟩ := rayReturn_piecewiseSyndeticResidues k large mono
    (raySchedule_in_returnSpan θ positive k E mono error lattice large)
  have addComb (c : J → ℕ) : (∑ j, c j • d j) ∈ N :=
    N.sum_mem fun j _ => N.nsmul_mem (recur (d j) (hd j)) (c j)
  refine ⟨W, subset, many, fun t ht u hu before P => ?_⟩
  obtain ⟨p, m, diff⟩ := coset t ht u hu before
  let a := ∑ j, m j • d j
  let b := ∑ j, p j • d j
  have read : a + (k u-k t) = b := by
    funext i
    have scale (n : ℕ) (v : I → ℕ) : (n • v) i = n * v i :=
      show n • v i = n * v i from nsmul_eq_mul _ _
    simpa only [a, b, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, scale, add_comm] using diff i
  have hb : ∀ P, σ b P ∈ L ↔ P ∈ L := addComb p
  have ha : ∀ P, σ a P ∈ L ↔ P ∈ L := addComb m
  have comp : σ b P = σ a (σ (k u-k t) P) := by rw [← read, σadd, RingHom.comp_apply]
  change σ (k u-k t) P ∈ L ↔ P ∈ L
  rw [← ha (σ (k u-k t) P), ← comp, hb P]

end ArticleI.Manuscript
