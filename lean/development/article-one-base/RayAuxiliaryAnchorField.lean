import RayOrbitCoefficients
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The simple branch and the orbit matrix evaluate in the prescribed
algebraic closure at an algebraic anchor. This makes the normalizing
constant gauge a matrix over K. -/

namespace ArticleI.Manuscript

open MvPolynomial

set_option autoImplicit false

theorem rayAnchorPolynomialRoot_inField {I : Type} (x : I → K) (P : Polynomial (MvPolynomial I K))
    (y : ℂ)
    (simple : (P.map (eval₂Hom embed (fun i => embed (x i)))).derivative.eval y ≠ 0)
    (root : (P.map (eval₂Hom embed (fun i => embed (x i)))).eval y = 0) :
    ∃ a : K, embed a = y := by
  let e := eval x
  have eq : embed.comp e = eval₂Hom embed (fun i => embed (x i)) := by
    apply MvPolynomial.ringHom_ext <;> simp [e, RingHom.comp_apply]
  let Q := P.map e
  have mapEq : Q.map embed = P.map (eval₂Hom embed (fun i => embed (x i))) := by
    rw [Polynomial.map_map, eq]
  have nz : Q ≠ 0 := by
    intro hz
    apply simple
    rw [← mapEq, hz, Polynomial.map_zero, Polynomial.derivative_zero, Polynomial.eval_zero]
  have alg : IsAlgebraic K y := ⟨Q, nz, by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, mapEq]
    exact root⟩
  let _ : Algebra.IsIntegral ℚ K := ⟨fun a => isAlgebraic_iff_isIntegral.1
    (IntermediateField.isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 a.property))⟩
  have rat : IsAlgebraic ℚ y :=
    (isIntegral_trans (R := ℚ) (A := K) y (isAlgebraic_iff_isIntegral.1 alg)).isAlgebraic
  exact ⟨⟨y, (mem_algebraicClosure_iff).2 rat⟩, rfl⟩

noncomputable def rayOrbitAlgebraicValue {I : Type} (q : I → ℕ) (α : K) (s : I → ℕ) :
    RayOrbitRing q α →+* K :=
  IsLocalization.lift (M := orbitDenominators embed (rayBlockOrbitPoint q α))
    (g := eval (fun i => α ^ (q i ^ s i))) fun D =>
      isUnit_iff_ne_zero.2 fun hz => D.property s (by
        change eval₂ embed (fun i => embed (α ^ (q i ^ s i))) D.val = 0
        have h := hom_eval₂ D.val (RingHom.id K) embed (fun i => α ^ (q i ^ s i))
        rw [eval₂_id, RingHom.comp_id, hz, map_zero] at h
        exact h.symm)

theorem rayOrbitAlgebraicValue_embed {I : Type} (q : I → ℕ) (α : K) (s : I → ℕ) :
    embed.comp (rayOrbitAlgebraicValue q α s) = orbitRegularValue embed (rayBlockOrbitPoint q α) s := by
  apply IsLocalization.ringHom_ext (orbitDenominators embed (rayBlockOrbitPoint q α))
  apply RingHom.ext
  intro P
  have base : rayOrbitAlgebraicValue q α s (algebraMap (MvPolynomial I K) (RayOrbitRing q α) P) =
      eval (fun i => α ^ (q i ^ s i)) P := IsLocalization.lift_eq _ P
  simp only [RingHom.comp_apply, base, orbitRegularValue_polynomial]
  change embed (eval (fun i => α ^ (q i ^ s i)) P) =
    eval₂ embed (fun i => embed (α ^ (q i ^ s i))) P
  simpa only [eval₂_id, RingHom.comp_id] using
    hom_eval₂ P (RingHom.id K) embed (fun i => α ^ (q i ^ s i))

/-- The normalized relation matrix at the algebraic anchor may be
changed by one invertible matrix over K, so it equals the prescribed
orbit matrix at that anchor. -/
theorem rayAnchorGauge_inField {I Y : Type} [Fintype Y] [DecidableEq Y]
    (x : I → K) (P : Polynomial (MvPolynomial I K)) (y : ℂ)
    (simple : (P.map (eval₂Hom embed (fun i => embed (x i)))).derivative.eval y ≠ 0)
    (root : (P.map (eval₂Hom embed (fun i => embed (x i)))).eval y = 0)
    (N : Matrix Y Y (Polynomial (MvPolynomial I K))) (den : MvPolynomial I K)
    (T : Matrix Y Y K) (unitT : T.det ≠ 0) :
    let ev := eval₂Hom embed (fun i => embed (x i))
    let S := (ev den)⁻¹ • N.map (Polynomial.eval₂RingHom ev y)
    S.det ≠ 0 →
    ∃ B D : Matrix Y Y K, B * D = 1 ∧ D * B = 1 ∧ B.map embed * S = T.map embed := by
  let ev := eval₂Hom embed (fun i => embed (x i))
  let S := (ev den)⁻¹ • N.map (Polynomial.eval₂RingHom ev y)
  dsimp only
  intro unitS
  obtain ⟨z, rfl⟩ := rayAnchorPolynomialRoot_inField x P y simple root
  let A : Matrix Y Y K := (eval x den)⁻¹ • N.map (Polynomial.eval₂RingHom (eval x) z)
  have scalar : embed.comp (eval x) = ev := by
    apply MvPolynomial.ringHom_ext <;> simp [ev, RingHom.comp_apply]
  have entries : A.map embed = S := by
    apply Matrix.ext
    intro i j
    change embed ((eval x den)⁻¹ * Polynomial.eval₂RingHom (eval x) z (N i j)) = _
    rw [map_mul, map_inv₀]
    have hden := DFunLike.congr_fun scalar den
    rw [show embed (eval x den) = ev den from hden]
    have evals : embed.comp (Polynomial.eval₂RingHom (eval x) z) =
        Polynomial.eval₂RingHom ev (embed z) := by
      apply Polynomial.ringHom_ext
      · intro v
        simpa [RingHom.comp_apply] using DFunLike.congr_fun scalar v
      · simp [RingHom.comp_apply]
    have hentry := DFunLike.congr_fun evals (N i j)
    change _ = (ev den)⁻¹ * Polynomial.eval₂RingHom ev (embed z) (N i j)
    rw [show embed (Polynomial.eval₂RingHom (eval x) z (N i j)) =
      Polynomial.eval₂RingHom ev (embed z) (N i j) from hentry]
  have unitA : A.det ≠ 0 := by
    intro hz
    apply unitS
    change S.det = 0
    rw [← entries]
    change (embed.mapMatrix A).det = 0
    rw [← embed.map_det, hz, map_zero]
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 unitT)
  obtain ⟨v, hv⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 unitA)
  let g := u*v⁻¹
  refine ⟨g, (g⁻¹ : (Matrix Y Y K)ˣ), g.val_inv, g.inv_val, ?_⟩
  have eq : (g : Matrix Y Y K) * A = T := by
    rw [← hv, ← hu]
    change ((g*v : (Matrix Y Y K)ˣ) : Matrix Y Y K) = (u : Matrix Y Y K)
    simp [g, mul_assoc]
  change ((g : Matrix Y Y K).map embed) * S = _
  rw [← entries, ← Matrix.map_mul, eq]

end ArticleI.Manuscript
