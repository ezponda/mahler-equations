import OperatorSeriesRead
import RayWindowCoordinates

/-! Exact pre-evaluation arrays for the mixed and ray Taylor factors. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset

/-- Labels remember the smooth multiplier, fixed initial dilation and
integral seed for each contribution. -/
structure WindowFactorExpansion (f : Series) where
  Tag : Type
  terms : ℕ → Finset Tag
  smooth : Tag → ℕ
  initial : Tag → ℕ
  seed : Tag → IntegralSeedLabel
  scalar : Tag → K
  smoothPositive : ∀ t, 0 < smooth t
  initialPositive : ∀ t, 0 < initial t
  read : ∀ n : ℕ, PowerSeries.coeff n f =
    ∑ t ∈ terms n, scalar t * PowerSeries.coeff n (V (smooth t*initial t) (seed t).series)

def WindowFactorExpansion.weight {f : Series} (e : WindowFactorExpansion f) (n : ℕ) (t : e.Tag) : K :=
  e.scalar t * PowerSeries.coeff n (V (e.smooth t*e.initial t) (e.seed t).series)

/-- An actual mixed row retains every smooth exponent and its original
seed. No normalization of the coefficient at the mark is used. -/
def mixedFactorExpansion {S : Alphabet} (hs : PrimeSet S) (B : RowRing S)
    (label : IntegralSeedLabel) :
    WindowFactorExpansion (operateRow hs B label.series) where
  Tag := S →₀ ℕ
  terms := operatorTerms hs
  smooth := index S
  initial := fun _ => 1
  seed := fun _ => label
  scalar := fun a => MvPowerSeries.coeff a B
  smoothPositive := indexPos hs
  initialPositive := fun _ => by decide
  read := fun n => by
    simpa only [mul_one] using operateRow_read hs B label.allowed.1 n

theorem operatorTerms_mem {S : Alphabet} (hs : PrimeSet S) (n : ℕ) (a : S →₀ ℕ) :
    a ∈ operatorTerms hs n ↔ index S a ≤ n := by
  simp only [operatorTerms,Set.Finite.mem_toFinset,Set.mem_preimage,Set.mem_Iio,Nat.lt_succ_iff]

theorem mixedFactorExpansion_shape {S : Alphabet} (hs : PrimeSet S) (B : RowRing S)
    (label : IntegralSeedLabel) (n : ℕ) (t : (mixedFactorExpansion hs B label).Tag) :
    t ∈ (mixedFactorExpansion hs B label).terms n ↔ (mixedFactorExpansion hs B label).smooth t ≤ n := by
  change t ∈ operatorTerms hs n ↔ index S t ≤ n
  exact operatorTerms_mem hs n t

/-- The nonzero contributions to a ray factor have smooth parts equal
to actual powers of a single base. Parallel translations keep their
own labels even if they give equal Taylor degrees. -/
theorem rayFactorExpansion {f : Series} (zf : PowerSeries.constantCoeff f = 0)
    (ray : rayEquation f) :
    ∃ (e : WindowFactorExpansion f) (q : ℕ), 2 ≤ q ∧
      (∀ n t, t ∈ e.terms n ↔ e.smooth t ≤ n) ∧
      ∀ t : e.Tag, e.scalar t ≠ 0 → ∃ k : ℕ, e.smooth t = q^k := by
  obtain ⟨q,hq,u,Q,U,I,inst,scalar,d,label,_,_,_,dp,line,eq⟩ := rayWindowCoordinates zf ray
  let S := q.primeFactors
  have hs : PrimeSet S := fun _ hp => Nat.prime_of_mem_primeFactors hp
  let e : WindowFactorExpansion f :=
    { Tag := I × (S →₀ ℕ)
      terms := fun n => univ ×ˢ operatorTerms hs n
      smooth := fun t => index S t.2
      initial := fun t => d t.1
      seed := fun t => label t.1
      scalar := fun t => scalar t.1 * MvPowerSeries.coeff t.2 U
      smoothPositive := fun t => indexPos hs t.2
      initialPositive := fun t => dp t.1
      read := fun n => by
        rw [eq n,sum_product]
        simp only [mul_sum,mul_assoc]
        rfl }
  refine ⟨e,q,hq,?_,?_⟩
  · intro n t
    change t ∈ (univ : Finset I) ×ˢ operatorTerms hs n ↔ index S t.2 ≤ n
    exact ⟨fun h => (operatorTerms_mem hs n t.2).mp (mem_product.mp h).2,
      fun h => mem_product.mpr ⟨mem_univ _,(operatorTerms_mem hs n t.2).mpr h⟩⟩
  · intro t nz
    obtain ⟨k,_,ek⟩ := line t.2 (right_ne_zero_of_mul nz)
    exact ⟨k,ek⟩

namespace WindowRawArrays

variable {J : Type} {g : J → Series}
variable (e : ∀ j, WindowFactorExpansion (g j))

/-- The filter factor has a singleton label at each degree. Each
monomial occurrence has the original occurrence label followed by
its independent seed and operator label. -/
def Tag (m : J →₀ ℕ) : Option (Σ i : J, Fin (m i)) → Type
  | none => Unit
  | some i => (e i.1).Tag

def terms (m : J →₀ ℕ) : (i : Option (Σ j : J, Fin (m j))) → ℕ → Finset (Tag e m i)
  | none, _ => {()}
  | some i, n => (e i.1).terms n

def weight (W : Polynomial K) (m : J →₀ ℕ) :
    (i : Option (Σ j : J, Fin (m j))) → ℕ → Tag e m i → K
  | none, n, _ => W.coeff n
  | some i, n, t => (e i.1).weight n t

/-- The Cartesian expansion applies to the actual Taylor coefficient,
before grouping by boxes or discarding any fibre. -/
theorem read (P : MvPolynomial J ℚ) (W : Polynomial K) (n : ℕ) :
    PowerSeries.coeff n (filtered g P W) =
      ∑ m ∈ P.support,
        algebraMap ℚ K (P.coeff m) *
          ∑ l ∈ (LabelledCoefficients.filterCopies m).finsuppAntidiag n,
            ∑ p ∈ (LabelledCoefficients.filterCopies m).pi (fun i => terms e m i (l i)),
              ∏ i ∈ (LabelledCoefficients.filterCopies m).attach,
                weight e W m i.val (l i.val) (p i.val i.property) := by
  apply LabelledCoefficients.expandEachOccurrence g P W n (Tag e) (terms e) (weight e W)
  intro m i d
  cases i with
  | none =>
    change PowerSeries.coeff d (W : Series) = ∑ _t ∈ ({()} : Finset Unit), W.coeff d
    rw [Polynomial.coeff_coe,Finset.sum_singleton]
  | some i => exact (e i.1).read d

end WindowRawArrays
end ArticleI.Manuscript
