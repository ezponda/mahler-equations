import RayCertifiedCocycles
import ReciprocalRayRelation

/-! Stable rational transport for a given cocycle. The arithmetic
witness attached to that cocycle is retained downstream. -/
namespace ArticleI.Manuscript

open Filter
open scoped BigOperators

set_option autoImplicit false

private noncomputable def orbitEvaluationGerm {A : Type} [CommRing A] (l : Filter ℕ)
    (ev : ℕ → A →+* ℂ) : A →+* Germ l ℂ :=
  (Germ.coeRingHom l).comp
    { toFun := fun a t => ev t a
      map_zero' := by funext t; simp
      map_one' := by funext t; simp
      map_add' := by intro a b; funext t; exact map_add (ev t) a b
      map_mul' := by intro a b; funext t; exact map_mul (ev t) a b }

private theorem germ_fraction_agrees {I : Type} (q : I → ℕ) (α : K) (l : Filter ℕ)
    (s : ℕ → I → ℕ) (e : FractionRing (MvPolynomial I K) →+* Germ l ℂ)
    (onBase : ∀ P : MvPolynomial I K, e (algebraMap _ _ P) =
      Germ.ofFun fun t => MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α (s t)) P) :
    e.comp (rayOrbitToFraction q α) =
      orbitEvaluationGerm l (fun t => orbitRegularValue embed (rayBlockOrbitPoint q α) (s t)) := by
  apply IsLocalization.ringHom_ext (orbitDenominators embed (rayBlockOrbitPoint q α))
  apply RingHom.ext
  intro P
  change e (rayOrbitToFraction q α (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P)) =
    Germ.ofFun fun t => orbitRegularValue embed (rayBlockOrbitPoint q α) (s t) (algebraMap _ _ P)
  have mapEq : rayOrbitToFraction q α (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P) =
      algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) P := by
    unfold rayOrbitToFraction
    exact IsLocalization.map_eq _ P
  rw [mapEq, onBase]
  simp only [orbitRegularValue_polynomial]

set_option maxHeartbeats 1500000 in
theorem reciprocalOrbitRelationsOfCocycle
    (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (b : ℕ) (hb : 2 ≤ b)
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q (1/(b:K))))
    (atZero : ∀ i, M i 0 = 1)
    (cocycle : ∀ s d e : I → ℕ, rayEvaluatedBlockMatrix M s (d+e) =
      rayEvaluatedBlockMatrix M s d * rayEvaluatedBlockMatrix M (s+d) e)
    (nonzero : ∀ d : I → ℕ, (rayEvaluatedBlockTrajectory M d).det ≠ 0) :
    let α : K := 1/(b:K)
    let F := FractionRing (MvPolynomial I K)
    ∃ (k : I → ℕ → ℕ) (E : ℕ),
        (∀ t i, 0 < k i t) ∧ (∀ i, Monotone (k i)) ∧
        (∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E) ∧
        (∀ a : I → ℚ, (∑ i, (a i : ℝ) / Real.log (q i : ℝ)) = 0 →
          ∀ t, (∑ i, a i * (k i t : ℚ)) = 0) ∧
        let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (fun i => k i t)
        let rows (t : ℕ) (ij : Sigma U × Sigma U) :=
          rayEvaluatedBlockTrajectory M (fun i => k i t) ij.1 ij.2
        ∃ (Z : Set ℕ) (C : Matrix (Sigma U) (Sigma U) (AlgebraicClosure F)),
          RayPiecewiseSyndetic Z ∧ C.det ≠ 0 ∧
          (∀ Y ⊆ Z, RayPiecewiseSyndetic Y → orbitRelationIdeal coeff rows Y = orbitRelationIdeal coeff rows Z) ∧
          (∀ P ∈ orbitRelationIdeal coeff rows Z,
            MvPolynomial.aeval (fun ij => C ij.1 ij.2) (MvPolynomial.map (rayOrbitToFraction q α) P) = 0) ∧
          ∃ W ⊆ Z, RayPiecewiseSyndetic W ∧
            ∀ t ∈ W, ∀ u ∈ W, t ≤ u →
              let d (i : I) := k i u - k i t
              let a : RayOrbitRing q α →+* AlgebraicClosure F :=
                (algebraMap F (AlgebraicClosure F)).comp (rayOrbitToFraction q α)
              ∀ P ∈ orbitRelationIdeal coeff rows Z,
                MvPolynomial.eval₂Hom (a.comp (rayAdvanceRegular q d α))
                  (fun ij => (C * (rayRegularBlockMatrix M d).map a) ij.1 ij.2) P = 0 := by
  let α : K := 1/(b:K)
  obtain ⟨k, E, kp, mono, error, lattice⟩ := scalarRayLatticeSchedule q hq
  refine ⟨k, E, kp, mono, error, lattice, ?_⟩
  let s (t : ℕ) (i : I) := k i t
  let coeff (t : ℕ) := orbitRegularValue embed (rayBlockOrbitPoint q α) (s t)
  let B (t : ℕ) := rayEvaluatedBlockTrajectory M (s t)
  let rows (t : ℕ) (ij : Sigma U × Sigma U) := B t ij.1 ij.2
  obtain ⟨Z, large, stable⟩ := exists_stableOrbitRelationIdeal coeff rows
  obtain ⟨e, C, onBase, cn, relations⟩ := exists_reciprocalRayRelationMatrix subspace q hq
    independent k E error b hb Z large B (fun t _ => nonzero (s t))
  have agree : e.comp (rayOrbitToFraction q α) = orbitEvaluationGerm (atTop ⊓ 𝓟 Z) coeff := by
    apply germ_fraction_agrees q α _ s e
    intro P
    have point (t : ℕ) (i : I) : rayBlockOrbitPoint q α (s t) i = (b : ℂ)⁻¹ ^ (q i ^ k i t) := by
      change embed ((1 / (b : K)) ^ (q i ^ k i t)) = _
      rw [one_div, map_pow, map_inv₀, map_natCast]
    refine (onBase P).trans (congrArg (Germ.ofFun (l := atTop ⊓ 𝓟 Z)) (funext fun t => ?_))
    exact congrArg (fun x => MvPolynomial.eval₂ embed x P) (funext (point t)).symm
  have relationZero (P : MvPolynomial (Sigma U × Sigma U) (RayOrbitRing q α))
      (member : P ∈ orbitRelationIdeal coeff rows Z) :
      MvPolynomial.aeval (fun ij => C ij.1 ij.2) (MvPolynomial.map (rayOrbitToFraction q α) P) = 0 := by
    apply relations
    have he := (mem_stableOrbitRelationIdeal_iff_germ coeff rows large stable P).mp member
    change MvPolynomial.eval₂Hom e (fun ij => Germ.ofFun fun t => rows t ij)
      (MvPolynomial.map (rayOrbitToFraction q α) P) = 0
    rw [MvPolynomial.eval₂Hom_map_hom, agree]
    exact he
  refine ⟨Z, C, large, cn, stable, relationZero, ?_⟩
  have positive (i : I) : 0 < (Real.log (q i : ℝ))⁻¹ :=
    inv_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < q i by have := hq i; omega)))
  have growth (t : ℕ) (i : I) : |(s t i : ℝ) - t * (Real.log (q i : ℝ))⁻¹| ≤ E := by
    simpa only [div_eq_mul_inv] using error t i
  have lattice' (a : I → ℚ) (eq : (∑ i, (a i : ℝ) * (Real.log (q i : ℝ))⁻¹) = 0) :
      ∀ t, (∑ i, a i * (s t i : ℚ)) = 0 :=
    lattice a (by simpa only [div_eq_mul_inv] using eq)
  have covers (P : MvPolynomial I K) (hn : P ≠ 0) :
      ∃ v : I → ℕ, MvPolynomial.eval₂ embed (rayBlockOrbitPoint q α v) P ≠ 0 := by
    have big : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have nonvanishing := scalarAlgebraicPolynomialEventuallyNonzero subspace q hq independent
      k E error (b : ℝ)⁻¹ (inv_pos.mpr (zero_lt_one.trans big)) (inv_lt_one_of_one_lt₀ big) P hn
    obtain ⟨t, ht⟩ := nonvanishing.exists
    refine ⟨s t, ?_⟩
    have point (i : I) : rayBlockOrbitPoint q α (s t) i = (b : ℂ)⁻¹ ^ (q i ^ k i t) := by
      change embed ((1 / (b : K)) ^ (q i ^ k i t)) = _
      rw [one_div, map_pow, map_inv₀, map_natCast]
    rw [funext point]
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using ht
  obtain ⟨W, sub, many, transport⟩ := rayCocycleIdeal_transport M atZero cocycle covers _ positive
    s E mono growth lattice' large stable
  refine ⟨W, sub, many, ?_⟩
  intro t ht u hu before
  dsimp only
  intro P member
  let d := s u-s t
  let a := (algebraMap (FractionRing (MvPolynomial I K))
    (AlgebraicClosure (FractionRing (MvPolynomial I K)))).comp (rayOrbitToFraction q α)
  let σ := rayOrbitPullback (rayAdvanceRegular q d α) (rayRegularBlockMatrix M d)
  have moved := (transport t ht u hu before P).mpr member
  have zero := relationZero (σ P) moved
  change MvPolynomial.eval₂Hom (a.comp (rayAdvanceRegular q d α))
    (fun ij => (C * (rayRegularBlockMatrix M d).map a) ij.1 ij.2) P = 0
  rw [← rayOrbitPullback_eval]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at zero
  exact zero

end ArticleI.Manuscript
