import Exact.Equivalence
import Exact.RationalSpan
import Exact.SampleClearing

/-! The two remaining inputs for reciprocal integers. Both have rational
coefficients. The ray input excludes every common two-prime subfamily. -/
noncomputable section
namespace ArticleI
open scoped Classical

def withinPair {I : Type} (g : I → Series) :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∀ i, SolutionOn {p,q} (g i)

def rayInput :=
  ∀ (T : Alphabet) (b : ℕ), 2 ≤ b → ∀ (I : Type) [Fintype I] (g : I → Series),
    (∀ i, SolutionOn T (g i)) → (∀ i, rationalCoefficients (g i)) →
    (∀ i, rayEquation (g i)) → ¬ withinPair g → LinearIndependent K (cl ∘ g) →
    ∀ z, Values g (1/(b:K)) z → AlgebraicIndependent ℚ z

def windowConstruction :=
  ∀ (S : Alphabet), PrimeSet S → 3 ≤ S.card → ∀ b : ℕ, 2 ≤ b →
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn S (f i)) →
    (∀ i, rationalCoefficients (f i)) → LinearIndependent K (cl ∘ f) →
    ∃ (T : Alphabet) (J : Type) (_ : Fintype J) (g : J → Series) (rays : Set J),
      S ⊆ T ∧ (∀ j, SolutionOn T (g j)) ∧ (∀ j, rationalCoefficients (g j)) ∧
      (∀ j ∈ rays, rayEquation (g j)) ∧ LinearIndependent K (cl ∘ g) ∧
      (∀ i, cl (f i) ∈ Submodule.span K (Set.range (cl ∘ g))) ∧
      ∀ z, Values g (1/(b:K)) z →
        AlgebraicIndependent ℚ (z ∘ (Subtype.val : rays → J)) → sampleSupply g z rays

theorem rayReduction (two : TwoPrimes) (ray : rayInput)
    (T : Alphabet) (b : ℕ) (hb : 2 ≤ b) (I : Type) [Fintype I] (g : I → Series)
    (hs : ∀ i, SolutionOn T (g i)) (rat : ∀ i, rationalCoefficients (g i))
    (dir : ∀ i, rayEquation (g i)) (li : LinearIndependent K (cl ∘ g))
    (z : I → ℂ) (v : Values g (1/(b:K)) z) : AlgebraicIndependent ℚ z := by
  by_cases pair : withinPair g
  · obtain ⟨p,q,hp,hq,ne,sol⟩ := pair
    have ind := (atPointIff (reciprocalDisc hb)).mp
      (two p q hp hq ne _ (reciprocalDisc hb))
    exact (ind I g sol li z v).restrictScalars (algebraMap ℚ K).injective
  exact ray T b hb I g hs rat dir pair li z v

theorem reciprocalReduction (two : TwoPrimes) (ray : rayInput) (build : windowConstruction) :
    Reciprocal := by
  intro S hs b hb
  by_cases small : S.card ≤ 2
  · exact smallAlphabet two S hs small _ (reciprocalDisc hb)
  apply specialize (reciprocalDisc hb)
  apply rationalSuffices hs (reciprocalDisc hb)
  intro I _ f hf rf li y vals
  obtain ⟨T,J,inst,g,rays,_,sol,rat,dir,ind,inside,make⟩ := build S hs (by omega) b hb I f hf rf li
  let z := fun j => ∑' n, term (g j) (embed (1/(b:K))) n
  have v : Values g (1/(b:K)) z := fun j =>
    (converges (sol j) _ (reciprocalDisc hb).2).of_norm.hasSum
  have yr := rayReduction two ray T b hb rays (g ∘ Subtype.val) (fun i => sol _) (fun i => rat _)
    (fun i => dir _ i.property) (ind.comp _ Subtype.val_injective) (z ∘ Subtype.val) (fun i => v _)
  exact (auxiliarySpan vals v li inside (windowIndependence hb v yr (windowsOfSamples sol rat (make z v yr)))).restrictScalars
    (algebraMap ℚ K).injective
end ArticleI
