import ArticleStatements
import Mathlib.RingTheory.Localization.FractionRing
import Exact.Inputs

noncomputable section
namespace ArticleI.Manuscript
open MvPolynomial Finset
open scoped Classical

/-- Rational functions inside the fraction field of formal series. -/
def rationalGerms (F : Type) [Field F] : IntermediateField F (FractionRing (PowerSeries F)) :=
  IntermediateField.adjoin F (Set.range fun p : Polynomial F =>
    algebraMap (PowerSeries F) (FractionRing (PowerSeries F)) (p : PowerSeries F))

def asGerm {F : Type} [Field F] (f : PowerSeries F) :
    FractionRing (PowerSeries F) := algebraMap _ _ f

def functionalRankIdeal {F : Type} [Field F] {ι : Type} [Fintype ι]
    (x : ι → FractionRing (PowerSeries F)) (r : ℕ) :=
  let L := rationalGerms F
  Algebra.trdeg L (IntermediateField.adjoin L (Set.range x)) = (r : Cardinal) ∧
  RingHom.ker (aeval x : MvPolynomial ι L →ₐ[L] FractionRing (PowerSeries F)).toRingHom =
    Ideal.span {P | ∃ (c : ι → F) (k : L),
      ∑ i, algebraMap F (FractionRing (PowerSeries F)) (c i) * x i =
        algebraMap L (FractionRing (PowerSeries F)) k ∧
      P = (∑ i, C (algebraMap F L (c i)) * X i) - C k}

def MainFunctional :=
  ∀ (S : Alphabet) (ι : Type) [Fintype ι] (a : Family S ι),
    functionalRankIdeal (asGerm ∘ a.series) (operatorRank a.D a.numerator) ∧
    functionalRankIdeal (fun i => asGerm (PowerSeries.map embed (a.series i)))
      (operatorRank a.D a.numerator)

def OrderContact :=
  ∀ (S : Alphabet) (ι : Type) [Fintype ι] (a : Family S ι),
    LinearIndependent K (cl ∘ a.series) → ∀ d : ℕ, ∃ C : ℕ,
    ∀ H : ℕ, ∀ P : MvPolynomial (Option ι) K, P ≠ 0 → Degrees H d P →
      ∃ n ≤ C*(H+1), PowerSeries.coeff n
        (aeval (formalInputs a.series (fun _ => 0)) P) ≠ 0

def eulerLet (s : ℕ) (n : ℕ) := (n : K)^s

theorem coeffEuler (s n : ℕ) (f : Series) :
    PowerSeries.coeff n (euler s f) = eulerLet s n * PowerSeries.coeff n f := by
  induction s with
  | zero => simp [euler,eulerLet]
  | succ s ih =>
    rw [euler,Function.iterate_succ_apply',← euler]
    simp only [theta,PowerSeries.coeff_mk,ih,eulerLet,pow_succ]
    ring

theorem eulerDilate (s d : ℕ) (f : Series) :
    euler s (V d f) = (d : K)^s • V d (euler s f) := by
  apply PowerSeries.ext
  intro n
  simp only [coeffEuler,PowerSeries.coeff_smul,V,PowerSeries.coeff_mk,smul_eq_mul,eulerLet]
  by_cases h : d ∣ n
  · rw [if_pos h,if_pos h,← mul_assoc,← mul_pow,← Nat.cast_mul,
       Nat.mul_div_cancel' h]
  · simp [h]

def DerivativeRank :=
  ∀ (S : Alphabet) (ι : Type) [Fintype ι] (source target : Family S ι) (s : ι → ℕ),
    (∀ i, target.series i = euler (s i) (source.series i)) →
    ∀ α, Mark α →
      ∃ y, Values target.series α y ∧
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
          (operatorRank target.D target.numerator : Cardinal)

theorem derivativeRank (h : MainPrescribed) : DerivativeRank := by
  intro S ι fi source target s eq α mark
  obtain ⟨y,vy,rk,_⟩ := (h S α mark ι target).2
  exact ⟨y,vy,rk.trans (by rw [coordinateRank target])⟩

def lambertField (α : K) :=
  IntermediateField.adjoin (Lattice.F α) {Lattice.T Set.univ (embed α)}

def EnlargedLambertSelection :=
  ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ i, (p i).Prime) ∧
    ∀ α : K, InDisc α →
      AlgebraicIndependent (lambertField α)
        (fun I : Lattice.Label p => Lattice.T I.val (embed α)) ∧
      (∀ I : Lattice.Label p, AlgebraicIndependent (lambertField α)
        (fun n : Lattice.Dilation => Lattice.T I.val (embed α^n.val))) ∧
      AlgebraicIndependent (lambertField α)
        (fun I : Lattice.Label p => Lattice.T Set.univ (embed α) - Lattice.T I.val (embed α)) ∧
      ∀ (ι : Type) [Fintype ι] (I : ι → Set ℕ) (n : ι → ℕ),
        (∀ i, Lattice.Primes (I i)) → (∀ i, (I i).Infinite ∧ ((I i) \ Set.range p).Finite) → (∀ i, 0 < n i) →
        ∀ S, Lattice.Valid S I n →
          let y := fun i => Lattice.T (I i) (embed α ^ n i)
          Algebra.trdeg (lambertField α)
            (IntermediateField.adjoin (lambertField α) (Set.range y)) =
              (Lattice.classSum S I n : Cardinal) ∧
          RingHom.ker (aeval y : MvPolynomial ι (lambertField α) →ₐ[lambertField α] ℂ).toRingHom =
            Ideal.span (Lattice.relations (lambertField α) (Lattice.table S I n))

end ArticleI.Manuscript

namespace ArticleI.Manuscript
open MvPolynomial
open scoped Classical

theorem solution {S : Alphabet} {I : Type} (a : Family S I) (i : I) :
    SolutionOn S (a.series i) :=
  ⟨a.primes,a.normalized i,a.D,by intro h; simpa [h] using a.unit,
    (a.equation i).symm ▸ expressionAllowed a.primes (a.numerator i)⟩

theorem orderContactOfOrder (h : ∀ S : Alphabet, PrimeSet S → OrderOfContact S) :
    OrderContact := by
  intro S I fi a
  exact h S a.primes I a.series (solution a)

theorem orderContactPair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {I : Type} [Fintype I] (a : Family {p,q} I) :
    LinearIndependent K (cl ∘ a.series) → ∀ d : ℕ, ∃ C : ℕ,
    ∀ H : ℕ, ∀ P : MvPolynomial (Option I) K, P ≠ 0 → Degrees H d P →
      ∃ n ≤ C*(H+1), PowerSeries.coeff n
        (aeval (formalInputs a.series (fun _ => 0)) P) ≠ 0 :=
  (orderOfSlopes hp hq ne (slopesFromPeriod hp (pairPeriods p q hp hq ne)))
    I a.series (solution a)

end ArticleI.Manuscript
