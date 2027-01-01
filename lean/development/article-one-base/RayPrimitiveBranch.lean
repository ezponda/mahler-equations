import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.Integral

/-! Algebraic preparation for the analytic realization in Lemma 8.11.
A single primitive element represents all matrix entries, and a
nonzero constant coefficient detects any loss of invertibility. -/
namespace ArticleI.Manuscript
open Polynomial
open scoped IntermediateField

set_option autoImplicit false

theorem rayAlgebraicMatrix_primitive {F Ω J : Type} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] [Finite J] (C : Matrix J J Ω) :
    ∃ (π : Ω) (T : Matrix J J (Polynomial F)),
      (minpoly F π).Monic ∧ (minpoly F π).Separable ∧ aeval π (minpoly F π) = 0 ∧
      ∀ i j, aeval π (T i j) = C i j := by
  let src : Set Ω := Set.range fun ij : J × J => C ij.1 ij.2
  let L : IntermediateField F Ω := IntermediateField.adjoin F src
  let _ : Finite src := (Set.finite_range _).to_subtype
  let _ : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral (R := F) x
  obtain ⟨πL, generates⟩ := Field.exists_primitive_element F L
  let π : Ω := πL
  have intπ : IsIntegral F π := Algebra.IsIntegral.isIntegral π
  have repr (i j : J) : ∃ T : Polynomial F, aeval π T = C i j := by
    let x : L := ⟨C i j, IntermediateField.mem_adjoin_of_mem F (Set.mem_range_self (i,j))⟩
    have top : x ∈ Algebra.adjoin F {πL} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsAlgebraic.of_finite F πL), generates]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at top
    obtain ⟨T, eq⟩ := top
    refine ⟨T, ?_⟩
    have eqΩ := congrArg (fun z : L => (z : Ω)) eq
    exact (Polynomial.aeval_algHom_apply L.val πL T).trans eqΩ
  choose T lift using repr
  exact ⟨π, T, minpoly.monic intπ, Algebra.IsSeparable.isSeparable F π, minpoly.aeval F π, lift⟩

/-- The nonzero constant coefficient of the minimal polynomial of
the determinant gives a polynomial certificate valid in the
coefficient field before choosing an analytic branch. -/
theorem rayAlgebraicMatrix_determinantCertificate {F Ω J : Type} [Field F] [Field Ω]
    [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Fintype J] [DecidableEq J]
    (C : Matrix J J Ω) (nonzero : C.det ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ P : Polynomial F,
      algebraMap F Ω c = C.det * aeval C.det P := by
  let f := minpoly F C.det
  have intDet : IsIntegral F C.det := Algebra.IsIntegral.isIntegral C.det
  have nz : f.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero intDet nonzero
  refine ⟨f.coeff 0, nz, -f.divX, ?_⟩
  have eval := congrArg (aeval C.det) (X_mul_divX_add f)
  have read : C.det * aeval C.det f.divX + algebraMap F Ω (f.coeff 0) = 0 := by
    simpa only [map_add, map_mul, aeval_X, aeval_C, f, minpoly.aeval] using eval
  rw [map_neg, mul_neg]
  exact eq_neg_of_add_eq_zero_right read

theorem rayPolynomial_clear {R F : Type} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (p : Polynomial F) :
    ∃ (a : R) (P : Polynomial R), a ≠ 0 ∧ P.map (algebraMap R F) = C (algebraMap R F a) * p := by
  let S := nonZeroDivisors R
  obtain ⟨a, a₀, read⟩ := IsLocalization.integerNormalization_spec S p
  refine ⟨a, IsLocalization.integerNormalization S p, mem_nonZeroDivisors_iff_ne_zero.mp a₀, ?_⟩
  have eq : a • p = C (algebraMap R F a) * p := by
    rw [Algebra.smul_def]
    rfl
  exact read.trans eq

/-- Clearing Bézout's identity gives a single nonzero marker.
Specializations where the marker is nonzero preserve the absence
of common roots for the two normalized polynomials. -/
theorem rayPolynomial_coprimeMarker {R F : Type} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (p q : Polynomial F) (hp : IsCoprime p q)
    (P Q : Polynomial R) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (pEq : P.map (algebraMap R F) = C (algebraMap R F a) * p)
    (qEq : Q.map (algebraMap R F) = C (algebraMap R F b) * q) :
    ∃ D : R, D ≠ 0 ∧ ∀ (T : Type) [Field T] (f : R →+* T), f D ≠ 0 → ∀ x : T,
      (P.map f).eval x = 0 → (Q.map f).eval x ≠ 0 := by
  obtain ⟨A, B, bezout⟩ := hp
  obtain ⟨c, U, hc, uEq⟩ := rayPolynomial_clear (R := R) A
  obtain ⟨e, V, he, vEq⟩ := rayPolynomial_clear (R := R) B
  let D := a*b*c*e
  have id : C (b*e) * U * P + C (a*c) * V * Q = C D := by
    apply Polynomial.map_injective _ (IsFractionRing.injective R F)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, pEq, qEq, uEq, vEq,
      map_mul]
    calc
      _ = C (algebraMap R F a) * C (algebraMap R F b) *
          C (algebraMap R F c) * C (algebraMap R F e) * (A * p + B * q) := by ring
      _ = _ := by
        rw [bezout, mul_one]
        simp only [D, map_mul]
  refine ⟨D, mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) he, ?_⟩
  intro T _ f hn x root hd
  have evaluated := congrArg (Polynomial.evalRingHom x) (congrArg (Polynomial.map f) id)
  change ((C (b*e) * U * P + C (a*c) * V * Q).map f).eval x = ((C D).map f).eval x at evaluated
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    eval_add, eval_mul, eval_C, root, hd, mul_zero, add_zero] at evaluated
  exact hn evaluated.symm

/-- A nonzero marker in the base ring certifies separability after
specialization. -/
theorem rayPrimitivePolynomial_specializationMarker {R F : Type} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (p : Polynomial F) (hp : p.Separable) :
    ∃ (P : Polynomial R) (a D : R), a ≠ 0 ∧ D ≠ 0 ∧
      P.map (algebraMap R F) = C (algebraMap R F a) * p ∧
      ∀ (T : Type) [Field T] (f : R →+* T), f D ≠ 0 → ∀ x : T,
        (P.map f).eval x = 0 → (P.map f).derivative.eval x ≠ 0 := by
  obtain ⟨a, P, pa, pEq⟩ := rayPolynomial_clear (R := R) p
  have derivativeEq : P.derivative.map (algebraMap R F) = C (algebraMap R F a) * p.derivative := by
    rw [← Polynomial.derivative_map, pEq, derivative_mul, derivative_C, zero_mul, zero_add]
  obtain ⟨D, dn, cert⟩ := rayPolynomial_coprimeMarker p p.derivative hp P P.derivative pa pa pEq derivativeEq
  refine ⟨P, a, D, pa, dn, pEq, fun T _ f nonzero x root => ?_⟩
  rw [Polynomial.derivative_map]
  exact cert T f nonzero x root

/-- At every specialization avoiding both markers, the cleared
monic primitive polynomial has a root with nonzero derivative. -/
theorem rayPrimitivePolynomial_specializationRoot {R F : Type} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (p : Polynomial F)
    (monic : p.Monic) (positive : 0 < p.natDegree) (separable : p.Separable) :
    ∃ (P : Polynomial R) (a D : R), a ≠ 0 ∧ D ≠ 0 ∧
      P.map (algebraMap R F) = C (algebraMap R F a) * p ∧
      ∀ (T : Type) [Field T] [IsAlgClosed T] (f : R →+* T), f a ≠ 0 → f D ≠ 0 →
        ∃ x : T, (P.map f).eval x = 0 ∧ (P.map f).derivative.eval x ≠ 0 := by
  obtain ⟨P, a, D, ha, hn, clear, simple⟩ :=
    rayPrimitivePolynomial_specializationMarker (R := R) p separable
  have leading : P.coeff p.natDegree = a := by
    apply IsFractionRing.injective R F
    have read := congrArg (fun q : Polynomial F => q.coeff p.natDegree) clear
    simpa only [coeff_map, coeff_C_mul, monic.coeff_natDegree, mul_one] using read
  refine ⟨P, a, D, ha, hn, clear, ?_⟩
  intro T _ _ f fa fD
  have notconstant : (P.map f).degree ≠ 0 := by
    intro constant
    have n : (P.map f).natDegree = 0 := natDegree_eq_of_degree_eq_some constant
    have hz : (P.map f).coeff p.natDegree = 0 := coeff_eq_zero_of_natDegree_lt (n ▸ positive)
    rw [coeff_map, leading] at hz
    exact fa hz
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P.map f) notconstant
  exact ⟨x, hx, simple T f fD x hx⟩

end ArticleI.Manuscript
