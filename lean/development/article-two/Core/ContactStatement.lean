import Core.ArithmeticStatement
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
namespace II105
open MvPolynomial Filter

/-- The order bound in Corollary 3.12 on an already constructed fixed family.
The map label records the relative label of each derivative coordinate.
The empty list is treated separately in the printed proof. -/
def UniformContact {E U : Type*} [Field E] (labels : U → ℕ)
    (Z : U → PowerSeries E) : Prop :=
  ∃ (B : MvPolynomial (Fin 3) ℝ),
    ∀ (m D L : ℕ) (emb : Fin m ↪ U),
      0 < m → 2 ≤ D → (∀ i, labels (emb i) ≤ L) →
      ∀ P : MvPolynomial (Option (Fin m)) E, P ≠ 0 → P.totalDegree ≤ D →
        finiteOrderLE (germ (Z ∘ emb) P)
          (eval (fun j => ![((Finset.univ.image (labels ∘ emb)).card:ℝ), Real.log L, Real.log D] j) B)

/-- Send the parameter x to the rational-function coefficient x and the
remaining variables to the polynomial variables over the rational field. -/
def rationalize {E : Type*} [Field E] {I : Type*} :
    MvPolynomial (Option I) E →ₐ[E] MvPolynomial I (RatFunc E) :=
  aeval (fun i => i.elim (C RatFunc.X) X)

def finiteEndomorphism {R : Type*} [CommRing R] (f : R →+* R) : Prop :=
  letI : Algebra R R := f.toAlgebra
  Module.Finite R R

/-- Finite polynomial map over E(x), expressed through a common denominator
and polynomial numerators. The denominator is regular and nonzero at zero. -/
def FiniteSystem {E : Type*} [Field E] (q t Δ : ℕ)
    (y : Fin t → PowerSeries E) (d : Polynomial E)
    (num : Fin t → MvPolynomial (Option (Fin t)) E) : Prop :=
  ∃ hq : q ≠ 0,
    d.coeff 0 ≠ 0 ∧ d.natDegree ≤ Δ ∧ (Polynomial.X * d).natDegree ≤ Δ ∧
    (∀ i, (num i).totalDegree ≤ Δ ∧
      (algebraMap (Polynomial E) (PowerSeries E) d) * y i =
      germ (fun j => PowerSeries.expand q hq (y j)) (num i)) ∧
    finiteEndomorphism (aeval (R := RatFunc E) (fun i =>
      C ((algebraMap (Polynomial E) (RatFunc E) d)⁻¹) * rationalize (num i))).toRingHom

/-- Explicit numerical conclusion of Theorem A.1, with independence over
E(x) expressed by nonvanishing of every nonzero cleared polynomial. -/
def MultiplicityEstimate {E : Type*} [Field E] [IsAlgClosed E] : Prop :=
  ∀ (q t D Δ : ℕ) (y : Fin t → PowerSeries E) (d : Polynomial E)
    (num : Fin t → MvPolynomial (Option (Fin t)) E),
    2 ≤ q → (q:E) ≠ 0 → 0 < t → 2 ≤ D → 2 ≤ Δ →
    (∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → germ y P ≠ 0) →
    FiniteSystem q t Δ y d num →
    let n := t+1
    let c := 8*n^2
    let L := q*Δ^n
    let Kstar := 2*n.factorial*c^(n*(n+1))
    let C₀ := D*L^2*Kstar^2
    let Bn := C₀^(n^2)
    ∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → P.totalDegree ≤ D →
      ∃ w ≤ D*(n*Bn)^(2*n^2), PowerSeries.coeff w (germ y P) ≠ 0

end II105
