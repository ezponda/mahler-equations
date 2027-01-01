import RayOrbitCocycle
import RayRecurrentIdeal

/-! Simultaneous coordinate dilations on the orbit coefficient ring
and polynomial pullback by right multiplication of the matrix
variables. This is the action used in Lemma 8.10. -/
namespace ArticleI.Manuscript
open scoped BigOperators

set_option autoImplicit false

noncomputable def rayAdvancePolynomial {I : Type} (q d : I → ℕ) :
    MvPolynomial I K →+* MvPolynomial I K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.X i ^ (q i ^ d i)

private theorem rayAdvancePolynomial_eval {I : Type} (q d : I → ℕ) (α : K) (s : I → ℕ)
    (P : MvPolynomial I K) :
    MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) (rayAdvancePolynomial q d P) =
    MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α (s+d)) P := by
  have eq : (MvPolynomial.eval₂Hom embed (rayBlockOrbitPoint q α s)).comp
      (rayAdvancePolynomial q d) =
      MvPolynomial.eval₂Hom embed (rayBlockOrbitPoint q α (s+d)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [rayAdvancePolynomial, RingHom.comp_apply]
    · intro i
      simp [rayAdvancePolynomial, RingHom.comp_apply, rayBlockOrbitPoint, pow_mul, pow_add]
  exact DFunLike.congr_fun eq P

/-- Each depth vector defines simultaneous monomial substitution.
Denominators remain regular because the product orbit is closed
under the depth-vector translation. -/
noncomputable def rayAdvanceRegular {I : Type} (q d : I → ℕ) (α : K) :
    RayOrbitRing q α →+* RayOrbitRing q α :=
  IsLocalization.map (M := orbitDenominators embed (rayBlockOrbitPoint q α))
    (T := orbitDenominators embed (rayBlockOrbitPoint q α))
    (RayOrbitRing q α) (rayAdvancePolynomial q d) fun P h => by
    change (∀ s, MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) (rayAdvancePolynomial q d P) ≠ 0)
    intro s
    rw [rayAdvancePolynomial_eval]
    exact h (s+d)

theorem rayAdvanceRegular_eval {I : Type} (q d : I → ℕ) (α : K) (s : I → ℕ) :
    (orbitRegularValue embed (rayBlockOrbitPoint q α) s).comp (rayAdvanceRegular q d α) =
      orbitRegularValue embed (rayBlockOrbitPoint q α) (s+d) := by
  apply IsLocalization.ringHom_ext (orbitDenominators embed (rayBlockOrbitPoint q α))
  apply RingHom.ext
  intro P
  change orbitRegularValue embed (rayBlockOrbitPoint q α) s
    (rayAdvanceRegular q d α (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P)) =
    orbitRegularValue embed (rayBlockOrbitPoint q α) (s+d) (algebraMap _ _ P)
  rw [rayAdvanceRegular, IsLocalization.map_eq, orbitRegularValue_polynomial,
    orbitRegularValue_polynomial, rayAdvancePolynomial_eval]

theorem rayAdvanceRegular_polynomial {I : Type} (q d : I → ℕ) (α : K) (P : MvPolynomial I K) :
    rayAdvanceRegular q d α (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P) =
      algebraMap (MvPolynomial I K) (RayOrbitRing q α) (rayAdvancePolynomial q d P) := by
  unfold rayAdvanceRegular
  exact IsLocalization.map_eq _ P

/-- The nonvanishing of every nonzero polynomial somewhere on the
full orbit makes evaluation of the regular coefficient ring faithful. -/
theorem rayOrbitRegular_eval_injective {I : Type} (q : I → ℕ) (α : K)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0)
    {r r' : RayOrbitRing q α}
    (eq : ∀ s, orbitRegularValue embed (rayBlockOrbitPoint q α) s r =
      orbitRegularValue embed (rayBlockOrbitPoint q α) s r') : r = r' := by
  obtain ⟨P, D, frac⟩ := IsLocalization.exists_mk'_eq
    (orbitDenominators embed (rayBlockOrbitPoint q α)) (r-r')
  have numZero : P = 0 := by
    by_contra pn
    obtain ⟨s, nonzero⟩ := separates P pn
    have read : orbitRegularValue embed (rayBlockOrbitPoint q α) s
        (IsLocalization.mk' (RayOrbitRing q α) P D) = 0 := by rw [frac, map_sub, eq s, sub_self]
    unfold orbitRegularValue at read
    have zero := (IsLocalization.lift_mk'_spec _ _ _ _).mp read
    rw [mul_zero] at zero
    exact nonzero zero
  apply sub_eq_zero.mp
  rw [← frac, numZero, IsLocalization.mk'_zero]

theorem rayAdvanceRegular_add {I : Type} (q d e : I → ℕ) (α : K)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0) :
    (rayAdvanceRegular q d α).comp (rayAdvanceRegular q e α) = rayAdvanceRegular q (d+e) α := by
  apply RingHom.ext
  intro r
  apply rayOrbitRegular_eval_injective q α separates
  intro s
  change orbitRegularValue embed (rayBlockOrbitPoint q α) s
      (rayAdvanceRegular q d α (rayAdvanceRegular q e α r)) =
    orbitRegularValue embed (rayBlockOrbitPoint q α) s (rayAdvanceRegular q (d+e) α r)
  have ed (s₀ : I → ℕ) (x : RayOrbitRing q α) := DFunLike.congr_fun (rayAdvanceRegular_eval q d α s₀) x
  have ee (s₀ : I → ℕ) (x : RayOrbitRing q α) := DFunLike.congr_fun (rayAdvanceRegular_eval q e α s₀) x
  have de := DFunLike.congr_fun (rayAdvanceRegular_eval q (d+e) α s) r
  simp only [RingHom.comp_apply] at ed ee de
  rw [ed, ee, de, add_assoc]

theorem rayAdvanceRegular_zero {I : Type} (q : I → ℕ) (α : K)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0) :
    rayAdvanceRegular q 0 α = RingHom.id _ := by
  apply RingHom.ext
  intro r
  apply rayOrbitRegular_eval_injective q α separates
  intro s
  have er := DFunLike.congr_fun (rayAdvanceRegular_eval q 0 α s) r
  simpa only [RingHom.comp_apply, add_zero, RingHom.id_apply] using er

/-- Pull back coefficient functions by a ring endomorphism, and
replace the matrix variable Y by YB. -/
noncomputable def rayOrbitPullback {A U : Type} [CommRing A] [Fintype U]
    (advance : A →+* A) (B : Matrix U U A) :
    MvPolynomial (U × U) A →+* MvPolynomial (U × U) A :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp advance) fun ij =>
    ∑ j, MvPolynomial.X (ij.1,j) * MvPolynomial.C (B j ij.2)

@[simp] theorem rayOrbitPullback_C {A U : Type} [CommRing A] [Fintype U]
    (advance : A →+* A) (B : Matrix U U A) (a : A) :
    rayOrbitPullback advance B (MvPolynomial.C a) = MvPolynomial.C (advance a) := by
  simp [rayOrbitPullback]

theorem rayOrbitPullback_eval {A U S : Type} [CommRing A] [Fintype U] [CommRing S]
    (ev : A →+* S) (advance : A →+* A) (B : Matrix U U A) (Y : Matrix U U S)
    (P : MvPolynomial (U × U) A) :
    MvPolynomial.eval₂Hom ev (fun ij => Y ij.1 ij.2) (rayOrbitPullback advance B P) =
      MvPolynomial.eval₂Hom (ev.comp advance)
        (fun ij => (Y * B.map ev) ij.1 ij.2) P := by
  have eq : (MvPolynomial.eval₂Hom ev (fun ij : U × U => Y ij.1 ij.2)).comp
      (rayOrbitPullback advance B) = MvPolynomial.eval₂Hom (ev.comp advance)
        (fun ij : U × U => (Y * B.map ev) ij.1 ij.2) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [RingHom.comp_apply]
    · intro ij
      simp [rayOrbitPullback, Matrix.mul_apply, Matrix.map_apply]
  exact DFunLike.congr_fun eq P

/-- Exact compatibility with composition of coefficient dilations
and multiplication of the corresponding cocycle matrices. -/
theorem rayOrbitPullback_comp {A U : Type} [CommRing A] [Fintype U]
    (advance next : A →+* A) (B D : Matrix U U A) :
    (rayOrbitPullback advance B).comp (rayOrbitPullback next D) =
      rayOrbitPullback (advance.comp next) (B * D.map advance) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [RingHom.comp_apply]
  · intro ij
    simp only [RingHom.comp_apply, rayOrbitPullback, MvPolynomial.eval₂Hom_X', map_sum, map_mul,
      MvPolynomial.eval₂Hom_C, Matrix.mul_apply, Matrix.map_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

theorem rayOrbitPullback_id {A U : Type} [CommRing A] [Fintype U] [DecidableEq U] :
    rayOrbitPullback (RingHom.id A) (1 : Matrix U U A) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp
  · intro ij
    simp [rayOrbitPullback, Matrix.one_apply, apply_ite]

/-- The pointwise companion cocycle is a rational-function cocycle
as soon as evaluations on the orbit separate the coefficient ring. -/
theorem rayRegularBlockMatrix_add {I : Type} [Fintype I] [DecidableEq I] {U : I → Type}
    [∀ i, Fintype (U i)] {q : I → ℕ} {α : K}
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (law : ∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
      rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0)
    (d e : I → ℕ) :
    rayRegularBlockMatrix M (d+e) =
      rayRegularBlockMatrix M d * (rayRegularBlockMatrix M e).map (rayAdvanceRegular q d α) := by
  apply Matrix.ext
  intro i j
  apply rayOrbitRegular_eval_injective q α separates
  intro s
  have lawEval := law s d e
  rw [← rayRegularBlockMatrix_eval, ← rayRegularBlockMatrix_eval, ← rayRegularBlockMatrix_eval] at lawEval
  have shift : ((rayRegularBlockMatrix M e).map (rayAdvanceRegular q d α)).map
        (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      (rayRegularBlockMatrix M e).map (orbitRegularValue embed (rayBlockOrbitPoint q α) (s+d)) := by
    apply Matrix.ext
    intro u v
    exact DFunLike.congr_fun (rayAdvanceRegular_eval q d α s) _
  change ((rayRegularBlockMatrix M (d+e)).map (orbitRegularValue embed (rayBlockOrbitPoint q α) s)) i j =
    ((rayRegularBlockMatrix M d * (rayRegularBlockMatrix M e).map (rayAdvanceRegular q d α)).map
      (orbitRegularValue embed (rayBlockOrbitPoint q α) s)) i j
  rw [Matrix.map_mul (f := orbitRegularValue embed _ s), shift]
  exact congrFun (congrFun lawEval i) j

/-- One recurring displacement gives invariant membership for the
actual polynomial pullback whenever the matrices obey the cocycle
identity on the matching pairs. -/
theorem rayOrbitPullback_recurrent {I U : Type} [Fintype U] (q d : I → ℕ) (α : K)
    (s : ℕ → I → ℕ) (B : Matrix U U (RayOrbitRing q α)) (rows : ℕ → Matrix U U ℂ)
    {Z Y : Set ℕ} (subset : Y ⊆ Z) (large : RayPiecewiseSyndetic Y)
    (next : Y → ℕ) (nextInZ : ∀ t, next t ∈ Z)
    (D : ℕ) (bound : ∀ t : Y, t.val ≤ next t + D ∧ next t ≤ t.val + D)
    (depth : ∀ t : Y, s (next t) = s t + d)
    (cocycle : ∀ t : Y, rows (next t) = rows t *
      B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) (s t))) :
    let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (s t)
    let matrix (t : ℕ) (ij : U × U) := rows t ij.1 ij.2
    (∀ X ⊆ Z, RayPiecewiseSyndetic X → orbitRelationIdeal ev matrix X = orbitRelationIdeal ev matrix Z) →
    ∀ P : MvPolynomial (U × U) (RayOrbitRing q α),
      rayOrbitPullback (rayAdvanceRegular q d α) B P ∈ orbitRelationIdeal ev matrix Z ↔
      P ∈ orbitRelationIdeal ev matrix Z := by
  let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (s t)
  let matrix (t : ℕ) (ij : U × U) := rows t ij.1 ij.2
  dsimp only
  intro stable P
  apply stableOrbitRelationIdeal_recurrent ev matrix subset large stable next nextInZ D bound _ _ P
  intro t Q
  change MvPolynomial.eval₂Hom (ev t) _ (rayOrbitPullback (rayAdvanceRegular q d α) B Q) = _
  rw [rayOrbitPullback_eval, ← cocycle t]
  have coeff : (ev t).comp (rayAdvanceRegular q d α) = ev (next t) := by
    unfold ev
    rw [rayAdvanceRegular_eval, depth t]
  rw [coeff]

/-- For each lower bound on spacing there is a recurring displacement
for which the stable ideal is invariant under the actual companion
substitution. -/
theorem rayCocycleIdeal_recurrentDisplacements {I : Type} [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] {q : I → ℕ} {α : K}
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (law : ∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
      rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e)
    (θ : I → ℝ) (positive : ∀ i, 0 < θ i) (k : ℕ → I → ℕ) (E : ℕ)
    (mono : ∀ i, Monotone fun t => k t i)
    (error : ∀ t i, |(k t i : ℝ) - t * θ i| ≤ E)
    {Z : Set ℕ} (large : RayPiecewiseSyndetic Z) :
    let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
    let matrix (t : ℕ) (ij : Sigma U × Sigma U) := rayEvaluatedBlockTrajectory M (k t) ij.1 ij.2
    (∀ X ⊆ Z, RayPiecewiseSyndetic X → orbitRelationIdeal ev matrix X = orbitRelationIdeal ev matrix Z) →
    ∃ B : ℕ, ∀ e : ℕ, ∃ d : I → ℕ,
      RayPiecewiseSyndetic {t ∈ Z |
        ∃ u ∈ Z, t+e ≤ u ∧ u ≤ t+e+B ∧ ∀ i, k u i = k t i + d i} ∧
      ∀ P : MvPolynomial (Sigma U × Sigma U) (RayOrbitRing q α),
        rayOrbitPullback (rayAdvanceRegular q d α) (rayRegularBlockMatrix M d) P ∈
          orbitRelationIdeal ev matrix Z ↔ P ∈ orbitRelationIdeal ev matrix Z := by
  let ev (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (k t)
  let rows (t : ℕ) := rayEvaluatedBlockTrajectory M (k t)
  dsimp only
  intro stable
  obtain ⟨B, recur⟩ := raySchedule_recurrentDisplacement θ positive k E mono error large
  refine ⟨B, fun e => ?_⟩
  obtain ⟨d, frequent⟩ := recur e
  refine ⟨d, frequent, ?_⟩
  let Y := {t ∈ Z | ∃ u ∈ Z, t+e ≤ u ∧ u ≤ t+e+B ∧ ∀ i, k u i = k t i + d i}
  have returns (t : Y) := t.property.2
  choose next inZ before after matching using returns
  have bound (t : Y) : t.val ≤ next t + (e+B) ∧ next t ≤ t.val + (e+B) := by
    have low := before t
    have high := after t
    omega
  have depth (t : Y) : k (next t) = k t + d := funext (matching t)
  have composition (t : Y) :
      rows (next t) = rows t * (rayRegularBlockMatrix M d).map (ev t) := by
    change rayEvaluatedBlockTrajectory M (k (next t)) =
      rayEvaluatedBlockTrajectory M (k t) *
        (rayRegularBlockMatrix M d).map (orbitRegularValue embed (rayBlockOrbitPoint q α) (k t))
    rw [depth t, rayRegularBlockMatrix_eval, rayEvaluatedBlockTrajectory, rayEvaluatedBlockTrajectory]
    simpa only [zero_add] using law 0 (k t) d
  exact rayOrbitPullback_recurrent q d α k (rayRegularBlockMatrix M d) rows
    (fun _ ht => ht.1) frequent next inZ (e+B) bound depth composition stable

end ArticleI.Manuscript
