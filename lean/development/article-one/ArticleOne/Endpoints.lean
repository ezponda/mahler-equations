/-
The theorems of Article I that need input (b), with that input as the instance argument `[ExternalInput.Logarithms]`.
-/
import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.Run102Real
import ArticleOne.Run102Sparse
import ArticleOne.Run102Jets
import ArticleOne.I6bA2Opening
import Mathlib

open ArticleI I4ExternalInputs
namespace Port103

/-- Input (b) for every finite set of primes. -/
theorem realQ [ExternalInput.Logarithms] : I4Base.AllPrimeLogs :=
  fun S hs => MahlerEquations.ArticleI.logs_of_logarithmBound ExternalInput.Logarithms.out S fun p hp => (hs p hp).two_le
theorem third [ExternalInput.Logarithms] : I4Base.A3 := I4R4Final.third realQ

theorem scalar [ExternalInput.Logarithms] {S : Alphabet} {L : Labels} {g : Series} {α : K} :
    type_of% (@I4Base.Run102.scalarValuePolynomial S L g α realQ) :=
  @I4Base.Run102.scalarValuePolynomial S L g α realQ

theorem sparse [ExternalInput.Logarithms] {S : Alphabet} {I : Type} [Fintype I] :
    type_of% (@I4Dispersa.Run102.monomialSeedOfRealQ S I _ realQ) :=
  @I4Dispersa.Run102.monomialSeedOfRealQ S I _ realQ

theorem measure [ExternalInput.Logarithms] {F I : Type} [Field F] [NumberField F] [Fintype I] {S : Alphabet} :
    type_of% (@I4Dispersa.R4.measure F I _ _ _ S realQ) :=
  @I4Dispersa.R4.measure F I _ _ _ S realQ

theorem euler [ExternalInput.Logarithms] {S : Alphabet} {L : Labels} {I : Type} [Fintype I] :
    type_of% (@I4Base.Operators.Run102.eulerJetsOfRealQ S L I _ realQ) :=
  @I4Base.Operators.Run102.eulerJetsOfRealQ S L I _ realQ

theorem ordinary [ExternalInput.Logarithms] {S : Alphabet} {L : Labels} {I : Type} [Fintype I] :
    type_of% (@I4Base.Operators.Run102.ordinaryJetsOfRealQ S L I _ realQ) :=
  @I4Base.Operators.Run102.ordinaryJetsOfRealQ S L I _ realQ

theorem lift [ExternalInput.Evertse] [ExternalInput.Logarithms] : type_of% (@I4Base.Run102.liftdegreeOfRealQ _ realQ) :=
  @I4Base.Run102.liftdegreeOfRealQ _ realQ

theorem homogeneous [ExternalInput.Evertse] [ExternalInput.Logarithms] : type_of% (@I4Base.Run102.homliftOfRealQ _ realQ) :=
  @I4Base.Run102.homliftOfRealQ _ realQ

theorem opening [ExternalInput.Evertse] [ExternalInput.Logarithms] : type_of% (@I6bA2.opening _ realQ) := I6bA2.opening realQ
end Port103
