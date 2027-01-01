import RayAuxiliaryGermEvaluation
import RayActualAnalyticCompanion

/-! Compatibility of the arithmetic localization with the analytic
forcing on the unit polydisc. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false

noncomputable def rayOrbitAnalyticCoefficients {I : Type} [Fintype I] (q s : I → ℕ)
    (α : K) (φ : (I → ℂ) → ℂ) : RayOrbitRing q α →+* Germ (𝓝 (rayBlockOrbitPoint q α s)) ℂ :=
  (rayBranchAnalytic (rayBlockOrbitPoint q α s) φ).comp (rayOrbitBranchLocalization q α s)

noncomputable def rayCoordinateAdvance {I : Type} (q d : I → ℕ) (z : I → ℂ) : I → ℂ :=
  fun i => z i ^ (q i ^ d i)

theorem rayCoordinateAdvance_point {I : Type} (q d s : I → ℕ) (α : K) :
    rayCoordinateAdvance q d (rayBlockOrbitPoint q α s) = rayBlockOrbitPoint q α (s+d) := by
  funext i
  simp [rayCoordinateAdvance, rayBlockOrbitPoint, pow_mul, pow_add]

theorem rayCoordinateAdvance_continuous {I : Type} (q d : I → ℕ) :
    Continuous (rayCoordinateAdvance q d) :=
  continuous_pi fun i => (continuous_apply i).pow _

private noncomputable def rayGermPullback {I : Type} (q d s : I → ℕ) (α : K) :
    Germ (𝓝 (rayBlockOrbitPoint q α (s+d))) ℂ →+* Germ (𝓝 (rayBlockOrbitPoint q α s)) ℂ where
  toFun g := g.compTendsto (rayCoordinateAdvance q d) (by
    rw [← rayCoordinateAdvance_point q d s α]
    exact (rayCoordinateAdvance_continuous q d).continuousAt)
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := Germ.inductionOn₂ a b fun _ _ => rfl
  map_mul' a b := Germ.inductionOn₂ a b fun _ _ => rfl

theorem rayOrbitAnalyticCoefficients_polynomial {I : Type} [Fintype I]
    (q s : I → ℕ) (α : K) (φ : (I → ℂ) → ℂ)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0)
    (P : MvPolynomial I K) :
    rayOrbitAnalyticCoefficients q s α φ (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P) =
      Germ.ofFun (fun z => eval₂ embed z P) := by
  have eq := rayOrbitBranchAnalytic_polynomial q s (0 : I → ℕ) α φ P
  dsimp only at eq
  rw [rayAdvanceRegular_zero q α separates] at eq
  simpa [rayOrbitAnalyticCoefficients] using eq

theorem rayOrbitAnalyticCoefficients_advance {I : Type} [Fintype I]
    (q s d : I → ℕ) (α : K) (φ ψ : (I → ℂ) → ℂ)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0) :
    (rayOrbitAnalyticCoefficients q s α φ).comp (rayAdvanceRegular q d α) =
      (rayGermPullback q d s α).comp (rayOrbitAnalyticCoefficients q (s+d) α ψ) := by
  apply IsLocalization.ringHom_ext (orbitDenominators embed (rayBlockOrbitPoint q α))
  apply RingHom.ext
  intro P
  simp only [RingHom.comp_apply, rayOrbitAnalyticCoefficients_polynomial _ _ _ _ separates]
  exact rayOrbitBranchAnalytic_polynomial q s d α φ P

private noncomputable def rayDiscPolynomial {I : Type} (i : I) :
    Polynomial K →+* MvPolynomial I K := Polynomial.eval₂RingHom C (X i)

private theorem rayDiscPolynomial_eval {I : Type} (i : I) (z : I → ℂ) (P : Polynomial K) :
    eval₂ embed z (rayDiscPolynomial i P) = P.eval₂ embed (z i) := by
  have eq : (eval₂Hom embed z).comp (rayDiscPolynomial i) = Polynomial.eval₂RingHom embed (z i) := by
    apply Polynomial.ringHom_ext <;> simp [rayDiscPolynomial, RingHom.comp_apply]
  exact DFunLike.congr_fun eq P

theorem rayOrbitPoint_inside {I : Type} (q s : I → ℕ) (α : K) (inside : InDisc α)
    (hq : ∀ i, 2 ≤ q i) (i : I) :
    ‖rayBlockOrbitPoint q α s i‖ < 1 := by
  rw [rayBlockOrbitPoint, map_pow, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) inside.2 (pow_ne_zero _ (by have := hq i; omega))

theorem rayCyclotomic_offDisc {D : Polynomial K} (cyc : Cyclotomic D) {z : ℂ}
    (inside : ‖z‖ < 1) : D.eval₂ embed z ≠ 0 := by
  intro hz
  obtain ⟨m, hm, root⟩ := cyc z hz
  have small := pow_lt_one₀ (norm_nonneg z) inside hm.ne'
  rw [← norm_pow, root, norm_one] at small
  exact (lt_irrefl _ small)

theorem rayOrbitAnalyticCoefficients_forcing {I : Type} [Fintype I]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (α : K) (inside : InDisc α) (i : I)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0)
    (R : Series) (rhs : AllowedRHS R) (r : RayOrbitRing q α)
    (values : ∀ s, HasSum (term R (rayBlockOrbitPoint q α s i))
      (orbitRegularValue embed (rayBlockOrbitPoint q α) s r))
    (s : I → ℕ) (φ : (I → ℂ) → ℂ) :
    rayOrbitAnalyticCoefficients q s α φ r =
      Germ.ofFun (fun z => rayAnalyticSum R (z i)) := by
  have conv := rhsConverges rhs
  obtain ⟨_, N, D, fraction, cyc⟩ := rhs
  let denom : orbitDenominators embed (rayBlockOrbitPoint q α) :=
    ⟨rayDiscPolynomial i D, fun s' => by
      rw [rayDiscPolynomial_eval]
      exact rayCyclotomic_offDisc cyc (rayOrbitPoint_inside q s' α inside hq i)⟩
  let n := rayDiscPolynomial i N
  let r' : RayOrbitRing q α := IsLocalization.mk' _ n denom
  have equality : r = r' := by
    apply rayOrbitRegular_eval_injective q α separates
    intro t
    unfold r' orbitRegularValue at *
    symm
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    change eval₂ embed (rayBlockOrbitPoint q α t) n =
      eval₂ embed (rayBlockOrbitPoint q α t) (rayDiscPolynomial i D)*_
    rw [rayDiscPolynomial_eval, rayDiscPolynomial_eval]
    have hn := rayOrbitPoint_inside q t α inside hq i
    rw [(values t).unique ((conv _ hn).of_norm.hasSum)]
    change _ = _ * rayAnalyticSum R (rayBlockOrbitPoint q α t i)
    rw [rayAnalyticSum_rational conv N D fraction _ hn (rayCyclotomic_offDisc cyc hn)]
    field_simp [rayCyclotomic_offDisc cyc hn]
  rw [equality]
  let e := rayOrbitAnalyticCoefficients q s α φ
  have product := congrArg e (IsLocalization.mk'_spec (RayOrbitRing q α) n denom)
  change e (r' * algebraMap (MvPolynomial I K) (RayOrbitRing q α) (rayDiscPolynomial i D)) =
    e (algebraMap (MvPolynomial I K) (RayOrbitRing q α) n) at product
  rw [map_mul, rayOrbitAnalyticCoefficients_polynomial _ _ _ _ separates,
    rayOrbitAnalyticCoefficients_polynomial _ _ _ _ separates] at product
  have regular : ∀ᶠ z in 𝓝 (rayBlockOrbitPoint q α s), ‖z i‖ < 1 :=
    (continuous_apply i).continuousAt.norm.eventually_lt continuousAt_const
      (rayOrbitPoint_inside q s α inside hq i)
  have read :
      (Germ.ofFun (l := 𝓝 (rayBlockOrbitPoint q α s)) (fun z => rayAnalyticSum R (z i))) *
        Germ.ofFun (fun z => eval₂ embed z (rayDiscPolynomial i D)) =
        Germ.ofFun (fun z => eval₂ embed z n) := by
    rw [← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [regular] with z hz
    change rayAnalyticSum R (z i) * eval₂ embed z (rayDiscPolynomial i D) = eval₂ embed z n
    rw [rayDiscPolynomial_eval, rayDiscPolynomial_eval, rayAnalyticSum_rational conv N D fraction _ hz
      (rayCyclotomic_offDisc cyc hz), div_mul_cancel₀ _ (rayCyclotomic_offDisc cyc hz)]
  have unit := (IsLocalization.map_units (RayOrbitRing q α) denom).map e
  change IsUnit (e (algebraMap (MvPolynomial I K) (RayOrbitRing q α) (rayDiscPolynomial i D))) at unit
  rw [rayOrbitAnalyticCoefficients_polynomial _ _ _ _ separates] at unit
  exact unit.mul_right_cancel (product.trans read.symm)

theorem rayOrbitAnalyticCoefficients_step {I J : Type} [Fintype I] [Fintype J]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (α : K) (inside : InDisc α) (i : I)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0)
    (R : J → Series) (A : Matrix J J K) (rhs : ∀ j, AllowedRHS (R j))
    (B : Matrix (Option J) (Option J) (RayOrbitRing q α))
    (r : ℕ → J → K)
    (values : ∀ t j, HasSum (term (R j) (embed (α^(q i^t)))) (embed (r t j)))
    (numeric : ∀ s, B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      (homogeneousRayMatrix A (r (s i))).map embed)
    (s : I → ℕ) (φ : (I → ℂ) → ℂ) (u v : Option J) :
    rayOrbitAnalyticCoefficients q s α φ (B u v) =
      Germ.ofFun (fun z => rayAnalyticCompanionStep R A (z i) u v) := by
  let e := rayOrbitAnalyticCoefficients q s α φ
  have num (t : I → ℕ) (j l : Option J) :
      orbitRegularValue embed (rayBlockOrbitPoint q α) t (B j l) =
        embed (homogeneousRayMatrix A (r (t i)) j l) := congrFun (congrFun (numeric t) j) l
  have const (j l : Option J) (a : K) (eq : ∀ t : ℕ, homogeneousRayMatrix A (r t) j l = a) :
      e (B j l) = Germ.ofFun (fun _ => embed a) := by
    have same : B j l = rayOrbitConstant q α a := by
      apply rayOrbitRegular_eval_injective q α separates
      intro t
      rw [num, eq, rayOrbitConstant_value]
    rw [same]
    exact (rayOrbitAnalyticCoefficients_polynomial q s α φ separates (C a)).trans
      (congrArg Germ.ofFun (funext fun z => eval₂_C _ _ _))
  cases u <;> cases v
  · have one := const none none 1 (fun _ => rfl)
    simpa [e, rayAnalyticCompanionStep] using one
  · simpa [e, rayAnalyticCompanionStep] using const none (some _) 0 (fun _ => rfl)
  · apply rayOrbitAnalyticCoefficients_forcing q hq α inside i separates _ (rhs _) _ _ s φ
    intro t
    rw [num]
    exact values (t i) _
  · exact const (some _) (some _) (A _ _) (fun _ => rfl)

theorem rayOrbitAnalyticCoefficients_iterate {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (α : K) (inside : InDisc α) (i : I)
    (separates : ∀ P : MvPolynomial I K, P ≠ 0 →
      ∃ s : I → ℕ, eval₂ embed (rayBlockOrbitPoint q α s) P ≠ 0)
    (R : J → Series) (A : Matrix J J K) (rhs : ∀ j, AllowedRHS (R j))
    (B : Matrix (Option J) (Option J) (RayOrbitRing q α))
    (r : ℕ → J → K)
    (values : ∀ t j, HasSum (term (R j) (embed (α^(q i^t)))) (embed (r t j)))
    (numeric : ∀ s, B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s) =
      (homogeneousRayMatrix A (r (s i))).map embed)
    (s : I → ℕ) (φ : (I → ℂ) → ℂ) (n : ℕ) (u v : Option J) :
    rayOrbitAnalyticCoefficients q s α φ (rayRegularOrbitIterate q α i B n u v) =
      Germ.ofFun (fun z => rayAnalyticCompanionIterate (q i) R A (z i) n u v) := by
  classical
  let e := rayOrbitAnalyticCoefficients q s α φ
  have coord (s' t : I → ℕ) (same : s' i = t i) :
      B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) s') =
        B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) t) := by
    rw [numeric, numeric, same]
  let d (n : ℕ) : I → ℕ := Function.update 0 i n
  have dself (n : ℕ) : d n i = n := by simp [d]
  have append (n : ℕ) : rayRegularOrbitIterate q α i B (n+1) =
      rayRegularOrbitIterate q α i B n * B.map (rayAdvanceRegular q (d n) α) := by
    ext j l
    apply rayOrbitRegular_eval_injective q α separates
    intro t
    have scalar := DFunLike.congr_fun (rayAdvanceRegular_eval q (d n) α t)
    have plus := rayRegularOrbitIterate_add_eval q α i B coord n 1 t (t+d n) (by simp [dself])
    have single : rayRegularOrbitIterate q α i B 1 = B := by simp [rayRegularOrbitIterate, Matrix.map_one]
    rw [single] at plus
    have mapEq : (B.map (rayAdvanceRegular q (d n) α)).map
        (orbitRegularValue embed (rayBlockOrbitPoint q α) t) =
        B.map (orbitRegularValue embed (rayBlockOrbitPoint q α) (t+d n)) := by
      ext k m
      exact scalar (B k m)
    change ((rayRegularOrbitIterate q α i B (n+1)).map
        (orbitRegularValue embed (rayBlockOrbitPoint q α) t)) j l =
      ((rayRegularOrbitIterate q α i B n * B.map (rayAdvanceRegular q (d n) α)).map
        (orbitRegularValue embed (rayBlockOrbitPoint q α) t)) j l
    rw [Matrix.map_mul, mapEq, plus]
  induction n generalizing u v with
  | zero =>
    by_cases same : u = v
    · simp [rayRegularOrbitIterate, rayAnalyticCompanionIterate, Matrix.one_apply, same] <;> rfl
    · simp [rayRegularOrbitIterate, rayAnalyticCompanionIterate, same] <;> rfl
  | succ n ih =>
    have compare (a b : Option J) :
        e (rayAdvanceRegular q (d n) α (B a b)) =
          Germ.ofFun (fun z => rayAnalyticCompanionStep R A (z i ^ (q i ^ n)) a b) := by
      have move := DFunLike.congr_fun (rayOrbitAnalyticCoefficients_advance q s (d n) α φ φ separates) (B a b)
      change e (rayAdvanceRegular q (d n) α (B a b)) =
        rayGermPullback q (d n) s α (rayOrbitAnalyticCoefficients q (s+d n) α φ (B a b)) at move
      rw [rayOrbitAnalyticCoefficients_step q hq α inside i separates R A rhs B r values numeric] at move
      have tendsto : Tendsto (rayCoordinateAdvance q (d n))
          (𝓝 (rayBlockOrbitPoint q α s)) (𝓝 (rayBlockOrbitPoint q α (s+d n))) := by
        rw [← rayCoordinateAdvance_point q (d n) s α]
        exact (rayCoordinateAdvance_continuous q (d n)).continuousAt
      change _ = (Germ.ofFun (fun z => rayAnalyticCompanionStep R A (z i) a b)).compTendsto
        (rayCoordinateAdvance q (d n)) tendsto at move
      simpa only [Germ.coe_compTendsto, Function.comp_def, rayCoordinateAdvance, dself] using move
    change e (rayRegularOrbitIterate q α i B (n+1) u v) = _
    rw [append, Matrix.mul_apply, map_sum]
    change (∑ j, e (rayRegularOrbitIterate q α i B n u j *
      rayAdvanceRegular q (d n) α (B j v))) =
      Germ.ofFun (fun z => (rayAnalyticCompanionIterate (q i) R A (z i) n *
        rayAnalyticCompanionStep R A (z i ^ (q i ^ n))) u v)
    simp only [map_mul, show ∀ a b, e (rayRegularOrbitIterate q α i B n a b) = _ from ih,
      compare, Matrix.mul_apply, ← Germ.coe_mul]
    let h (z : I → ℂ) (j : Option J) := rayAnalyticCompanionIterate (q i) R A (z i) n u j *
      rayAnalyticCompanionStep R A (z i ^ (q i ^ n)) j v
    change (∑ j, (Germ.coeRingHom (𝓝 (rayBlockOrbitPoint q α s))) (fun z => h z j)) =
      (Germ.coeRingHom (𝓝 (rayBlockOrbitPoint q α s))) (fun z => ∑ j, h z j)
    rw [← map_sum]
    congr 1
    funext z
    simp


end ArticleI.Manuscript
