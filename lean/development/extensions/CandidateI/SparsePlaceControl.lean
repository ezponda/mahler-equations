import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.SparsePlaceCorollary

/-!
# Control of Corollary `sp:finite`: an instance at a finite place

The hypotheses of `seedAtPlace` at a finite place hold for `α = 2` at some finite place `v` of `ℚ`
(necessarily the place over `2`), where `α` is not in the unit disc of the given complex embedding.
For the symbol `B = (1 - X)⁻¹` over `S = {2}`, whose series is `∑ z^(2^n)`, the theorem gives that
the value at `2` in the completed algebraic closure at `v` is transcendental over `ℚ̄`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.SparsePlace.Control
open ArticleI ArticleI.Manuscript I4Contacto NumberField MvPolynomial
open I4Base.Operators (polynomialRows)
open scoped Classical

/-- Some finite place of `ℚ`, with some embedding of `ℚ̄`, contracts `2`; the given complex
embedding does not. -/
theorem exists_contracting : ∃ (v : FinitePlace ℚ) (φ : K →+* I4Descenso.evaluationField (.inr v)),
    ‖φ 2‖ < 1 ∧ ¬ ‖embed (2 : K)‖ < 1 := by
  obtain ⟨v, hv⟩ : ∃ v : FinitePlace ℚ, v (2 : ℚ) < 1 := by
    by_contra no
    push Not at no
    have one (v : FinitePlace ℚ) : v (2 : ℚ) = 1 :=
      le_antisymm (by simpa using (finitePlaceNatBounds v 2).1) (no v)
    have p := FinitePlace.prod_eq_inv_abs_norm (K := ℚ) (x := 2) two_ne_zero
    simp only [one, finprod_one, Algebra.norm_self, MonoidHom.id_apply] at p
    norm_num at p
  obtain ⟨φ, r⟩ := I4Descenso.evaluationEmbedding (.inr v) (algebraMap ℚ K)
  have n := I4Descenso.norm_evaluationPoint I4Descenso.defaultPlaceRealization r 2
  rw [map_ofNat] at n
  refine ⟨v, φ, n.trans_lt hv, ?_⟩
  rw [map_ofNat]
  norm_num

/-- The alphabet `{2}`. -/
def two : Alphabet := {2}

theorem two_prime : PrimeSet two := fun p hp => by
  rw [Finset.mem_singleton.mp hp]
  exact Nat.prime_two

/-- The denominator `1 - X`. -/
def den : MvPolynomial two K := 1 - X ⟨2, Finset.mem_singleton_self 2⟩

/-- The symbol `(1 - X)⁻¹`. -/
def symbol : RowRing two := (den : MvPowerSeries two K)⁻¹

theorem den_zero : constantCoeff den = 1 := by simp [den]

theorem den_mul : (den : RowRing two) * symbol = 1 := by
  refine MvPowerSeries.mul_inv_cancel _ ?_
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, den_zero]
  exact one_ne_zero

theorem symbol_regular : RegularOperator two symbol :=
  ⟨1, den, den_zero, by rw [den_mul, MvPolynomial.coe_one]⟩

theorem symbol_class {c : K} (h : c • symbol ∈ polynomialRows two) : c = 0 := by
  obtain ⟨P, hP⟩ := I4Base.Operators.mem_polynomialRows.mp h
  have e : den * P = C c := by
    apply MvPolynomial.coe_injective
    rw [MvPolynomial.coe_mul, hP, mul_smul_comm, den_mul, MvPolynomial.coe_C,
      MvPowerSeries.smul_eq_C_mul, mul_one]
  have z := congrArg (MvPolynomial.eval fun _ => (1 : K)) e
  simpa [den] using z.symm

/-- The value of `∑ z^(2^n)` at `2`, in the field at a place where `|2| < 1`, is transcendental. -/
theorem value_transcendental [ExternalInput.Logarithms] : ∃ (v : FinitePlace ℚ)
    (φ : K →+* I4Descenso.evaluationField (.inr v)), ‖φ 2‖ < 1 ∧
      @Transcendental K _ _ _ φ.toAlgebra (symbolValue φ symbol 2) := by
  obtain ⟨v, φ, lt, -⟩ := exists_contracting
  refine ⟨v, φ, lt, ?_⟩
  let _ := φ.toAlgebra
  have ideal := (seedAtPlace two_prime (fun _ : Unit => symbol) (fun _ => symbol_regular)
    (.inr v) φ two_ne_zero lt (fun _ => 0)).2
  have bot : Ideal.span (symbolRelations φ (fun _ : Unit => symbol) 2 fun _ => 0) = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨c, k, m, e, rfl⟩
    rw [Fintype.sum_unique] at m
    have c0 : c = 0 := funext fun _ => symbol_class m
    subst c0
    have k0 : k = 0 := φ.injective (by rw [e]; simp [symbolValue])
    simp [k0]
  rw [bot] at ideal
  have alg : AlgebraicIndependent K (xi (fun _ : Unit => symbol) φ 2 fun _ => 0) :=
    algebraicIndependent_iff_ker_eq_bot.mpr ideal
  have t := alg.transcendental ()
  have x : xi (fun _ : Unit => symbol) φ 2 (fun _ => 0) () = symbolValue φ symbol 2 := by
    rw [xi, map_zero, zero_add, symbolValue]
  rwa [x] at t

end CandidateI.SparsePlace.Control
