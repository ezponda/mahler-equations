import Mahler
import Exact.FunctionalRank
import Exact.ContactBasis

/-! Statement layer for several results whose printed scope exceeds the
current specialization endpoints. Definitions here state propositions. -/
noncomputable section
namespace ArticleI.Manuscript
open MvPolynomial
open scoped Classical
variable {ι : Type}

/-- The operator coordinates from §1, cleared by a common denominator
regular at zero. The same scalar equation is used for every entry. -/
structure Family (S : Alphabet) (ι : Type) where
  primes : PrimeSet S
  labels : Labels
  D : MvPolynomial S K
  unit : constantCoeff D = 1
  numerator : ι → labels → MvPolynomial S K
  series : ι → Series
  normalized : ∀ i, PowerSeries.constantCoeff (series i) = 0
  equation : ∀ i, applyOp S D (series i) = expression S labels (numerator i)
  conductor : ∀ l : labels, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S

def operatorSupport {S : Alphabet} (a : Family S ι) (n : ℕ) :=
  ∃ (i : ι) (l : a.labels) (B : RowRing S) (m : S →₀ ℕ),
    B * (a.D : RowRing S) = (a.numerator i l : RowRing S) ∧
    MvPowerSeries.coeff m B ≠ 0 ∧ n = index S m

/-- The reciprocal power condition in (1.2). The possible complex images
are expressed by the roots of the rational minimal polynomial. -/
def MarkAtExponent (α : K) (e : ℕ) :=
  0 < e ∧
  let β := (embed α)⁻¹ ^ e
  IsIntegral ℤ β ∧ ∀ z : ℂ, Polynomial.eval₂ (algebraMap ℚ ℂ) z (minpoly ℚ β) = 0 →
    z ≠ β → z ≠ (starRingEnd ℂ) β → ‖z‖ ≤ 1

def Mark (α : K) := InDisc α ∧ ∃ e, MarkAtExponent α e

def MainPrescribed :=
  ∀ (S : Alphabet) (α : K), Mark α →
    ∀ (ι : Type) [Fintype ι] (a : Family S ι),
      Specializes a.series α

def Face {S : Alphabet} (a : Family S ι) (p q : ℕ) :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ∃ (c C : ℝ) (bases : Finset ℕ),
    0 < c ∧ 1 ≤ C ∧ (∀ b ∈ bases, 1 < b) ∧
    ∀ n, operatorSupport a n →
      (n : ℝ) / ((p : ℝ)^padicValNat p n * (q : ℝ)^padicValNat q n) ≤ C ∨
      (padicValNat p n : ℝ) * Real.log p ≥ c * Real.log n - C ∨
      ∃ b ∈ bases, ∃ u j : ℕ, 1 ≤ u ∧ (u : ℝ) ≤ C ∧ n = u*b^j

def TwoPrimeFace :=
  ∀ (S : Alphabet) (ι : Type) [Fintype ι] (a : Family S ι) (p q : ℕ),
    Face a p q → ∀ α, InDisc α → Specializes a.series α

def theta (f : Series) : Series :=
  PowerSeries.mk fun n => (n : K) * PowerSeries.coeff n f

def euler (j : ℕ) (f : Series) : Series := (theta^[j]) f

def valuationSeries (S : Alphabet) (P : MvPolynomial S K) : Series :=
  PowerSeries.mk fun n => if n = 0 then 0 else eval (fun p => (padicValNat p.val n : K)) P

def constants (S : Alphabet) : Submodule K (MvPolynomial S K) :=
  LinearMap.range ((LinearMap.id : K →ₗ[K] K).smulRight (1 : MvPolynomial S K))

def WeightedValuations :=
  ∀ (S : Alphabet), PrimeSet S → ∀ (b : ℕ), 2 ≤ b →
  ∀ (ι : Type) [Fintype ι] (P : ι → MvPolynomial S K),
    ∃ y : ι → ℂ, Values (valuationSeries S ∘ P) (1/(b:K)) y ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Module.finrank K (Submodule.span K (Set.range ((constants S).mkQ ∘ P))) : Cardinal)

/-- The S-part removed from an integer in the minimal-sum lemma. -/
def outsidePart (S : Alphabet) (n : ℕ) := n / ∏ p ∈ S, p ^ padicValNat p n

def MinimalSums :=
  ∀ (S : Alphabet), PrimeSet S → ∀ (γ ε : ℝ), 0 < γ → 0 < ε →
  ∀ (bound : ℕ), ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (k : ℕ), k ≤ bound →
    ∀ y : Fin k → ℤ, (∀ i, y i ≠ 0) → (∑ i, y i) = 0 →
    (∀ s : Finset (Fin k), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, y i ≠ 0) →
    (∏ i, (outsidePart S (y i).natAbs : ℝ)) ≤ L ^ γ →
    ∀ i j, (max (Rat.num ((y i : ℚ) / y j)).natAbs
      (Rat.den ((y i : ℚ) / y j)) : ℝ) ≤ L ^ (γ+ε)

inductive ExteriorSeed
  | linear
  | regular (lam : ℚ) (pos : 0 < lam) (le : lam ≤ 1) (k : ℕ)

def exteriorPascalSeries (h : ExteriorSeed) : Series :=
  PowerSeries.mk fun n =>
    ∑ a ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
      let d := 2^a * 3^c
      let k := n/d
      if n = 0 ∨ ¬ d ∣ n then 0 else
        (Nat.choose (a+c) a : K) * match h with
          | .linear => if k = 1 then 1 else 0
          | .regular lam _ _ r => (k : K)^r * (algebraMap ℚ K lam)^k

def ExteriorPoles :=
  ∀ (b : ℕ), 2 ≤ b →
    ∃ y : ExteriorSeed × ℕ × ℕ → ℂ,
      (∀ j, HasSum (term (euler j.2.2 (exteriorPascalSeries j.1))
        (embed (1/(b:K)) ^ (2^j.2.1))) (y j)) ∧
      AlgebraicIndependent K y

theorem coordinateRank {S : Alphabet} [Fintype ι] (a : Family S ι) :
    classRank a.series = operatorRank a.D a.numerator :=
  (functionalRank a.primes (by intro h; simpa [h] using a.unit) a.normalized a.equation).2

end ArticleI.Manuscript
