import Core.ContactStatement
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
noncomputable section
namespace II108
open MvPolynomial
open II105 (germ rationalize)

def finiteEndomorphism {R : Type*} [CommRing R] (f : R →+* R) : Prop := f.Finite

theorem old_trivial {R : Type*} [CommRing R] (f : R →+* R) :
    II105.finiteEndomorphism f := Module.Finite.self R

theorem separated {k : Type*} [Field k] :
    let f : Polynomial k →+* Polynomial k := Polynomial.C.comp (Polynomial.evalRingHom 0)
    II105.finiteEndomorphism f ∧ ¬ finiteEndomorphism f := by
  intro f
  refine ⟨old_trivial _,fun h => ?_⟩
  have he := RingHom.Finite.to_isIntegral (f := f) h (Polynomial.X : Polynomial k)
  obtain ⟨P,hP,hz⟩ := he
  have hn := (hP.map (Polynomial.evalRingHom 0)).ne_zero
  apply hn
  rw [← Polynomial.eval₂_C_X (p := P.map (Polynomial.evalRingHom 0)),Polynomial.eval₂_map]
  exact hz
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

end II108
