import RayHolomorphicBranch
import RayAnalyticAnchor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Simultaneous analytic realization of all entries of the
algebraic relation matrix at an iterate in the prescribed class. -/
namespace ArticleI.Manuscript
open Polynomial Filter
open scoped Topology BigOperators

set_option autoImplicit false

private theorem rayPolynomials_clearFinite {R F J : Type} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype J] (p : J → Polynomial F) :
    ∃ (a : R) (P : J → Polynomial R), a ≠ 0 ∧
      ∀ j, (P j).map (algebraMap R F) = C (algebraMap R F a) * p j := by
  classical
  choose den num dn clear using fun j => rayPolynomial_clear (R := R) (p j)
  let a := ∏ j, den j
  have factors (j : J) : ∃ c : R, a = den j * c :=
    Finset.dvd_prod_of_mem den (Finset.mem_univ j)
  choose c factorsEq using factors
  refine ⟨a, fun j => C (c j) * num j, Finset.prod_ne_zero_iff.mpr (fun j _ => dn j), ?_⟩
  intro j
  rw [Polynomial.map_mul, Polynomial.map_C, clear, ← mul_assoc, ← Polynomial.C_mul, ← map_mul,
    mul_comm (c j) (den j), ← factorsEq j]

set_option maxHeartbeats 1300000 in
/-- The selected primitive root gives one analytic matrix with
nonzero determinant at an iterate of the same synchronized orbit.
Its representation and the defining primitive polynomial are
recorded before specialization. -/
theorem reciprocalRay_analyticMatrixRealization (subspace : RationalPadicSubspaceTheorem)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E)
    (b : ℕ) (hb : 2 ≤ b) {W : Set ℕ} (many : RayPiecewiseSyndetic W)
    (A : Matrix J J (AlgebraicClosure (FractionRing (MvPolynomial I K)))) (unit : A.det ≠ 0)
    (ρ : ℝ) (hp : 0 < ρ) (N : ℕ) :
    let R := MvPolynomial I K
    let F := FractionRing R
    let Ω := AlgebraicClosure F
    let e := (algebraMap F Ω).comp (algebraMap R F)
    let evalAt (x : I → ℂ) := MvPolynomial.eval₂Hom embed x
    let orbit (t : ℕ) (i : I) := (b : ℂ)⁻¹ ^ (q i ^ k i t)
    ∃ (π : Ω) (P : Polynomial R) (a D : R) (B : Matrix J J (Polynomial R)),
      a ≠ 0 ∧ D ≠ 0 ∧ P.map (algebraMap R F) = C (algebraMap R F a) * minpoly F π ∧
      B.map (Polynomial.eval₂RingHom e π) = e D • A ∧
      ∃ (t : ℕ) (y : ℂ) (φ : (I → ℂ) → ℂ), t ∈ W ∧ N ≤ t ∧
        (∀ i, ‖orbit t i‖ < ρ) ∧ evalAt (orbit t) D ≠ 0 ∧
        AnalyticAt ℂ φ (orbit t) ∧ φ (orbit t) = y ∧
        (P.map (evalAt (orbit t))).derivative.eval y ≠ 0 ∧
        (∀ᶠ x in 𝓝 (orbit t), (P.map (evalAt x)).eval (φ x) = 0) ∧
        let Ψ (x : I → ℂ) : Matrix J J ℂ :=
          (evalAt x D)⁻¹ • B.map (Polynomial.eval₂RingHom (evalAt x) (φ x))
        (∀ i j, AnalyticAt ℂ (fun x => Ψ x i j) (orbit t)) ∧ (Ψ (orbit t)).det ≠ 0 := by
  classical
  let R := MvPolynomial I K
  let F := FractionRing R
  let Ω := AlgebraicClosure F
  let f := algebraMap R F
  let e := (algebraMap F Ω).comp f
  let ev (x : I → ℂ) := MvPolynomial.eval₂Hom embed x
  let orbit (t : ℕ) (i : I) := (b : ℂ)⁻¹ ^ (q i ^ k i t)
  obtain ⟨π, Pmatrix, monic, separable, _, repr⟩ := rayAlgebraicMatrix_primitive (F := F) A
  let p := minpoly F π
  have integral : IsIntegral F π := Algebra.IsIntegral.isIntegral π
  obtain ⟨P, a, ds, ha, hs, pEq, simple⟩ := rayPrimitivePolynomial_specializationRoot (R := R)
    p monic (minpoly.natDegree_pos integral) separable
  obtain ⟨D, data, dNZ, scaled⟩ := rayPolynomials_clearFinite
    (R := R) (fun ij : J × J => Pmatrix ij.1 ij.2)
  let B : Matrix J J (Polynomial R) := fun i j => data (i,j)
  have matrix : B.map (Polynomial.eval₂RingHom e π) = e D • A := by
    apply Matrix.ext
    intro i j
    change Polynomial.eval₂ e π (B i j) = e D * A i j
    have read : (B i j).map f = C (f D) * Pmatrix i j := scaled (i,j)
    rw [← show aeval π ((B i j).map f) = Polynomial.eval₂ e π (B i j) from
      (Polynomial.eval₂_map (p := B i j) (f := f) (algebraMap F Ω) π)]
    rw [read, map_mul, aeval_C, repr]
    rfl
  have determinant : Polynomial.eval₂ e π B.det ≠ 0 := by
    change (Polynomial.eval₂RingHom e π) B.det ≠ 0
    rw [show (Polynomial.eval₂RingHom e π) B.det =
      (B.map (Polynomial.eval₂RingHom e π)).det from (Polynomial.eval₂RingHom e π).map_det B,
      matrix, Matrix.det_smul]
    have dE : e D ≠ 0 := (map_ne_zero_iff e
      ((algebraMap F Ω).injective.comp (IsFractionRing.injective R F))).mpr dNZ
    exact mul_ne_zero (pow_ne_zero _ dE) unit
  let detP := B.det.map f
  have detFrac : aeval π detP ≠ 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact determinant
  have coprime : IsCoprime p detP := by
    let _ : EuclideanDomain (Polynomial F) := Polynomial.instEuclideanDomain
    let _ : IsPrincipalIdealRing (Polynomial F) := EuclideanDomain.instIsPrincipalIdealRing
    let _ : IsBezout (Polynomial F) := IsBezout.of_isPrincipalIdealRing (Polynomial F)
    rcases (minpoly.irreducible integral).isCoprime_or_dvd detP with h | h
    · exact h
    · exact False.elim (detFrac (minpoly.dvd_iff.mp h))
  have detEq : B.det.map (algebraMap R F) = C (algebraMap R F 1) * detP := by
    simp [detP, f]
  obtain ⟨di, hi, noCommon⟩ := rayPolynomial_coprimeMarker p detP coprime P B.det ha one_ne_zero pEq detEq
  let markers (i : Fin 4) : R := if i=0 then a else if i=1 then ds else if i=2 then D else di
  have hz (i : Fin 4) : markers i ≠ 0 := by
    fin_cases i <;> simp [markers, ha, hs, dNZ, hi]
  obtain ⟨t, ht, htN, size, avoid⟩ := reciprocalRay_analyticAnchor subspace q hq independent k E error
    b hb many markers hz ρ hp N
  let x₀ := orbit t
  let g := ev x₀
  have an : g a ≠ 0 := by simpa [g, ev, x₀, orbit, markers] using avoid 0
  have sn : g ds ≠ 0 := by simpa [g, ev, x₀, orbit, markers] using avoid 1
  have dn : g D ≠ 0 := by simpa [g, ev, x₀, orbit, markers] using avoid 2
  have detn : g di ≠ 0 := by simpa [g, ev, x₀, orbit, markers] using avoid 3
  obtain ⟨y, root, sroot⟩ := simple ℂ g an sn
  obtain ⟨φ, analytic, atPoint, germ⟩ := rayPrimitivePolynomial_holomorphicBranch P x₀ y root sroot
  refine ⟨π, P, a, D, B, ha, dNZ, pEq, matrix, t, y, φ, ht, htN, size, dn, analytic, atPoint, sroot,
    germ, ?_, ?_⟩
  · intro i j
    change AnalyticAt ℂ (fun x => (ev x D)⁻¹ * (Polynomial.eval₂RingHom (ev x) (φ x)) (B i j)) x₀
    have param : AnalyticAt ℂ (fun x => (x, φ x)) x₀ := analyticAt_id.prod analytic
    have entry : AnalyticAt ℂ (fun x => (Polynomial.eval₂RingHom (ev x) (φ x)) (B i j)) x₀ := by
      have comp := (rayPrimitivePolynomial_graph_analytic (B i j) (x₀, φ x₀)).comp
        (f := fun x => (x, φ x)) (x := x₀) param
      change AnalyticAt ℂ (fun x => ((B i j).map (ev x)).eval (φ x)) x₀ at comp
      simpa only [Polynomial.eval_map, Polynomial.coe_eval₂RingHom] using comp
    have constPair : AnalyticAt ℂ (fun x : I → ℂ => (x,y)) x₀ := analyticAt_id.prod analyticAt_const
    have denominator : AnalyticAt ℂ (fun x => ev x D) x₀ :=
      (rayOrbitPolynomial_graph_analytic D (x₀,y)).comp
        (f := fun x : I → ℂ => (x,y)) (x := x₀) constPair
    exact (denominator.inv dn).mul entry
  · have nz : (B.det.map g).eval y ≠ 0 := noCommon ℂ g detn y root
    have nz' : (Polynomial.eval₂RingHom g y) B.det ≠ 0 := by
      simpa only [Polynomial.eval_map, Polynomial.coe_eval₂RingHom] using nz
    change ((g D)⁻¹ • B.map (Polynomial.eval₂RingHom g (φ x₀))).det ≠ 0
    rw [atPoint, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero dn)) (by
      rw [← show (Polynomial.eval₂RingHom g y) B.det =
        (B.map (Polynomial.eval₂RingHom g y)).det from (Polynomial.eval₂RingHom g y).map_det B]
      exact nz')

end ArticleI.Manuscript
