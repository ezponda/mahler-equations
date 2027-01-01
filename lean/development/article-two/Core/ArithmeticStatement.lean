import Core.Statements
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

noncomputable section
namespace II105
open MvPolynomial Filter
open scoped NumberField

def germ {E I : Type*} [Field E] (Z : I → PowerSeries E) (Q : MvPolynomial (Option I) E) :
    PowerSeries E :=
  aeval (fun i => i.elim PowerSeries.X Z) Q

def finiteOrderLE {E : Type*} [Field E] (f : PowerSeries E) (v : ℝ) : Prop :=
  ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 ∧ Real.log (2+n) ≤ v

def sumValue {E : Type*} [Field E] (σ : E →+* ℂ) (z : ℂ) (F : PowerSeries E) : ℂ :=
  ∑' n : ℕ, σ (PowerSeries.coeff n F) * z^n

/-- A nonnegative-coefficient polynomial bound, in the quantified form of (i).
The arithmetical degree in x is the degree in the variable none. -/
def ContactInput {E : Type*} [Field E] (t : ℕ → ℕ)
    (Z : (k : ℕ) → Fin (t k) → PowerSeries E) : Prop :=
  ∀ p₁ p₂ : Polynomial ℝ,
    (∀ i, 0 ≤ p₁.coeff i) → (∀ i, 0 ≤ p₂.coeff i) →
    ∃ p₃ : Polynomial ℝ, ∀ᶠ k in atTop,
      ∀ Q : MvPolynomial (Option (Fin (t k))) E, Q ≠ 0 →
        (∀ m ∈ Q.support, ((m.sum fun i e => if i.isSome then e else 0) : ℝ) ≤ p₁.eval (k:ℝ)) →
        Real.log (2 + Q.degreeOf none) ≤ p₂.eval (k:ℝ) →
        finiteOrderLE (germ (Z k) Q) (p₃.eval (k:ℝ))

/-- The absolute coefficient norm through T, not just the largest coefficient. -/
def TruncNorm {E : Type*} [Field E] (σ : E →+* ℂ) (F : PowerSeries E) (T : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (T+1), ‖σ (PowerSeries.coeff i F)‖

def CoefficientInput {E : Type*} [Field E] [NumberField E] (t : ℕ → ℕ)
    (Z : (k : ℕ) → Fin (t k) → PowerSeries E) : Prop :=
  ∃ C : PowerSeries E, PowerSeries.constantCoeff C = 1 ∧
    ∃ a : ℕ, 1 ≤ a ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ F, (F = C ∨ ∃ i, F = C * Z k i) →
        (∀ z : ℂ, ‖z‖ < 1 → ∀ σ : E →+* ℂ,
          Summable (fun n : ℕ => σ (PowerSeries.coeff n F) * z^n)) ∧
        ∀ T : ℕ, (∀ σ : E →+* ℂ, TruncNorm σ F T ≤ (T+2 : ℝ)^c) ∧
          ∀ i ≤ T, IsIntegral ℤ ((a : E)^⌈c * Real.log (T+2)⌉₊ * PowerSeries.coeff i F)

/-- Proposition 4.1 as an input proposition for a given changing tuple. -/
def ArithmeticCriterion {E : Type*} [Field E] [NumberField E]
    (q : ℕ) (α : E) (σ : E →+* ℂ) (t : ℕ → ℕ)
    (Z : (k : ℕ) → Fin (t k) → PowerSeries E) : Prop :=
  2 ≤ q → 0 < ‖σ α‖ → ‖σ α‖ < 1 →
  (∃ p : Polynomial ℝ, ∀ᶠ k in atTop, (t k : ℝ) ≤ p.eval (k:ℝ)) →
  (∀ᶠ k in atTop, ∀ i (z : ℂ), ‖z‖ < 1 →
    Summable (fun n : ℕ => σ (PowerSeries.coeff n (Z k i)) * z^n)) →
  ContactInput t Z → CoefficientInput t Z →
  ∀ (u : ℕ) (C₁ : ℝ), 0 < u → 0 < C₁ →
    ¬ (∀ᶠ k in atTop, ∃ W : MvPolynomial (Fin (t k)) (𝓞 E),
      W ≠ 0 ∧ W.totalDegree = u ∧
      (∀ m, ∀ τ : E →+* ℂ, ‖τ (W.coeff m : E)‖ ≤ Real.exp (Real.exp (C₁*k))) ∧
      eval₂ (σ.comp (algebraMap (𝓞 E) E)) (fun i => sumValue σ (σ α ^ q^k) (Z k i)) W = 0)

end II105
