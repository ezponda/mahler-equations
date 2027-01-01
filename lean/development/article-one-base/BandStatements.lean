import FurtherStatements

/-! Regular operator fractions, ray directions, and the band-rank
and separated-monomial propositions of §3. -/
noncomputable section
namespace ArticleI.Manuscript
open MvPolynomial Finset
open scoped Classical

def RegularOperator (S : Alphabet) (B : RowRing S) :=
  ∃ (N D : MvPolynomial S K), constantCoeff D = 1 ∧
    (D : RowRing S) * B = (N : RowRing S)

def rayMonomial (S : Alphabet) (u : S →₀ ℕ) := monomial u (1:K)

def rayOperator (S : Alphabet) (B : RowRing S) :=
  ∃ (u c : S →₀ ℕ) (N D : Polynomial K), u ≠ 0 ∧ D.coeff 0 = 1 ∧
    (Polynomial.aeval (rayMonomial S u) D : MvPolynomial S K) * B =
      (rayMonomial S c * Polynomial.aeval (rayMonomial S u) N : MvPolynomial S K)

def rayOperators (S : Alphabet) : Submodule K (RowRing S) :=
  Submodule.span K ({B | rayOperator S B} ∪ Set.range
    (fun P : MvPolynomial S K => (P : RowRing S)))

def BandRank :=
  ∀ (S : Alphabet), PrimeSet S → ∀ (I : Type) [Fintype I] (B : I → RowRing S),
    (∀ i, RegularOperator S (B i)) →
    LinearIndependent K ((rayOperators S).mkQ ∘ B) →
    ∀ J : ℕ, ∃ (C η L₀ : ℝ), 1 < C ∧ 0 < η ∧ 1 < L₀ ∧
      ∀ L ≥ L₀, ∀ centres : Fin J → (S → ℝ),
        Submodule.span K
          {v : I → K | ∃ a : S →₀ ℕ, L ≤ (index S a : ℝ) ∧ (index S a : ℝ) ≤ C*L ∧
            (∀ j, η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) - centres j‖) ∧
            v = fun i => MvPowerSeries.coeff a (B i)} = ⊤

def exponentDistance {S : Alphabet} (a b : S → ℤ) := ‖fun p : S => ((a p - b p : ℤ) : ℝ)‖

/-- A uniform formulation of the asymptotic separated-monomial assertion.
The embedding of the quotient into a field can be any injective one. -/
def SeparatedMonomials :=
  ∀ (S : Alphabet) (D : MvPolynomial S K), Irreducible D → constantCoeff D ≠ 0 →
    3 ≤ D.support.card →
    ∀ (F : Type) [Field F] [Algebra K F] (x : S → Fˣ),
      RingHom.ker (aeval (fun p => (x p : F)) : MvPolynomial S K →ₐ[K] F).toRingHom =
        Ideal.span {D} →
      ∀ (k : ℕ), 0 < k → ∀ δ : ℝ, 0 < δ → ∃ ε T₀ : ℝ, 0 < ε ∧ 0 < T₀ ∧
        ∀ T ≥ T₀, ∀ b : Fin k → S → ℤ, (∀ i j, i ≠ j → δ*T ≤ exponentDistance (b i) (b j)) →
          ∀ (N Q : Fin k → MvPolynomial S K),
            (∀ i, (N i).totalDegree ≤ ε*T ∧ (Q i).totalDegree ≤ ε*T ∧
              aeval (fun p => (x p : F)) (N i) ≠ 0 ∧ aeval (fun p => (x p : F)) (Q i) ≠ 0) →
            ∑ i, (aeval (fun p => (x p : F)) (N i) / aeval (fun p => (x p : F)) (Q i)) *
              ∏ p : S, (x p : F)^(b i p) ≠ 0

end ArticleI.Manuscript
