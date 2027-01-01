import WindowMultiplierGrid
import WindowIsolation

/-! The multiplier grid directly supplies the two exclusions used
for sums over subsets of actual box labels. -/
namespace ArticleI.Manuscript
open scoped Classical
open Filter Finset

abbrev WindowResidue (f : ℕ) := {a : Fin f // a.val.Coprime f}

structure WindowSlotGrid {I A : Type} [Fintype A] (S : Alphabet)
    (Q : I → ℕ) (H : A → ℕ) (slots : Finset I)
    (f fstar d k : ℕ) (L ρ δ : ℝ) where
  u : I → WindowResidue f → Fin k → ℕ
  unit : ∀ i ∈ slots, ∀ a j, L^ρ ≤ (u i a j : ℝ) ∧ (u i a j : ℝ) ≤ 2*(2*(k:ℝ)+1)*L^ρ ∧
    u i a j ≡ a.val.val [MOD f] ∧ (∀ p ∈ S, ¬ p ∣ u i a j)
  impulse : ∀ i ∉ slots, ∀ a j, u i a j = 1
  separation : ∀ i ∈ slots, ∀ a j j', j < j' → (1/(2*(k:ℝ)+1)) ≤
    (u i a j' : ℝ)/((2*(k:ℝ)+1)*L^ρ)-(u i a j : ℝ)/((2*(k:ℝ)+1)*L^ρ)
  sieve : ∀ i ∈ slots, ∀ a j (e : A → ℕ), (∀ x, e x ≤ d) → ∀ U : Finset A, ∀ s : ℕ,
    0 < s → s.primeFactors ⊆ S → (s:ℝ) ≤ L^2 →
    (∀ t : ℕ, 0 < t → (t:ℝ) ≤ L^(ρ/2) →
      u i a j*Q i ≠ (∑ x ∈ U, e x*H x)+t*s) ∧
    (∀ F : ℕ, F ≤ fstar → ⌊L^δ⌋₊ < F*(s/s.gcd (Q i)) →
      ¬ u i a j*Q i ≡ (∑ x ∈ U, e x*H x) [MOD s])

/-- Every slot and every residue are populated over a fixed tuple of
actual box labels. The data are uniform in the target tuple and the
catalogue at the current radius. The boxes may have equal size. -/
theorem windowTupleGrid (S : Alphabet) (hs : PrimeSet S) (ρ δ : ℝ)
    (ρp : 0 < ρ) (δp : 0 < δ) (f fstar d k : ℕ) (fp : 0 < f) (fsp : 0 < fstar)
    (A : Type) [Fintype A] :
    ∃ L : ℕ → ℝ, Tendsto L atTop atTop ∧ ∀ᶠ h : ℕ in atTop, 1 < L h ∧
      ∀ {I : Type} (Q : I → ℕ), (∀ i, 0 < Q i) → ∀ (H : A → ℕ) (slots : Finset I),
      Nonempty (WindowSlotGrid S Q H slots f fstar d k (L h) ρ δ) := by
  obtain ⟨L,inf,available⟩ := windowMultiplierGrid S hs ρ δ ρp δp f fstar d k fp fsp A
  refine ⟨L,inf,?_⟩
  filter_upwards [available] with h atRadius
  refine ⟨atRadius.1,?_⟩
  intro I Q positive H slots
  choose v cell sep sieve using fun i => atRadius.2 (Q i) (positive i) H
  let u (i : I) (a : WindowResidue f) (j : Fin k) := if i ∈ slots then v i a j else 1
  refine ⟨⟨u,?_,?_,?_,?_⟩⟩
  · intro i hi
    simpa [u,hi] using cell i
  · intro i hi
    simp [u,hi]
  · intro i hi
    simpa [u,hi] using sep i
  · intro i hi a j e bound U s sp sm cut
    obtain ⟨c,cb,cs⟩ := windowSieveSubset H e d bound U
    simpa [u,hi,cs] using sieve i a j c cb s sp sm cut

/-- The arithmetic tests apply to the exact occurrence terms used
by isolation. In particular no reduced modulus or candidate shift
has to be chosen after reading a partition. -/
theorem WindowSlotGrid.testsForOccurrences {I M A : Type} [Fintype A]
    {S : Alphabet} {Q : I → ℕ} {H : A → ℕ} {regular : Finset I}
    {f fstar d k : ℕ} {L ρ δ : ℝ} (grid : WindowSlotGrid S Q H regular f fstar d k L ρ δ)
    (residue : I → WindowResidue f) (cell : I → Fin k)
    (copies : M → WindowOccurrence S)
    (small : ℕ) (B : (small:ℝ) ≤ L^(ρ/2))
    (dilation : ∀ j, ((copies j).s:ℝ) ≤ L^2)
    (conductor : ∀ j, (copies j).label.conductor ≤ fstar)
    (e : A → ℕ) (degree : ∀ x, e x ≤ d) :
    (∀ i ∈ regular, ∀ (j : M) (U : Finset A), (copies j).t ≤ small →
      grid.u i (residue i) (cell i)*Q i ≠ (∑ x ∈ U, e x*H x)+(copies j).degree) ∧
    (∀ i ∈ regular, ∀ (j : M) (U : Finset A),
      ⌊L^δ⌋₊ < (copies j).label.conductor*((copies j).s/(copies j).s.gcd (Q i)) →
      ¬ grid.u i (residue i) (cell i)*Q i ≡ (∑ x ∈ U, e x*H x) [MOD (copies j).s]) := by
  constructor
  · intro i hi j U bound
    exact (grid.sieve i hi (residue i) (cell i) e degree U (copies j).s
      (copies j).dilationPositive (copies j).smooth (dilation j)).1
      (copies j).t (copies j).positive ((by exact_mod_cast bound : ((copies j).t:ℝ) ≤ small).trans B)
  · intro i hi j U bad
    exact (grid.sieve i hi (residue i) (cell i) e degree U (copies j).s
      (copies j).dilationPositive (copies j).smooth (dilation j)).2
      (copies j).label.conductor (conductor j) bad

end ArticleI.Manuscript
