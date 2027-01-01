import Statements.EffectiveSubspace
import EvertseSubspace
import MinimalSumHeight
import EvertseRationalDescent
import PublishedSubspaceInterface
import ArticleOne.I4DispersaExternal
import Mathlib.NumberTheory.Height.NumberField

/-!
# Trust interfaces of the formal development of Articles I and II

Each `...Interface` below is a CONDITIONAL interface: a proposition standing for a published
theorem that is not proved in this module. A theorem with such a hypothesis is conditional on it
and is never counted as proved. This module imports neither the subspace provider of project 11
(`P.*`, `Statements.EffectiveSubspaceProved`) nor the Matveev library (`Matveev.*`): it only states.

* `ProviderStatement`: the statement proved by project 11, `EffectiveSubspace.Statement`, an
  effective subspace theorem over number fields with an explicit height threshold.
* `SubspaceInterface`: the rational case of the `p`-adic subspace theorem (Schlickewei 1977; see
  W. M. Schmidt, *Diophantine Approximations and Diophantine Equations*, LNM 1467, 1991),
  for forms with rational coefficients and integer points, as stated in the formalization
  (`ArticleI.Manuscript.RationalPadicSubspaceTheorem`).
* `EvertseInterface`: Evertse's finiteness theorem for primitive non-degenerate zero sums
  (J.-H. Evertse, Compositio Math. 53 (1984), Corollary 1), input (a) of Article I, in the form
  `ArticleI.Manuscript.PrimitiveBandFiniteness` for every finite set of primes and every length.
* `MatveevInterface`: Matveev's lower bound for linear forms in logarithms, real case over `ℚ`
  with positive rational numbers (Bugeaud, Mignotte and Siksek, Ann. of Math. 163 (2006),
  Theorem 9.4, `D = 1`), the same proposition as `I4ExternalInputs.MatveevRealQ`.
* `BakerInterface`: for every finite set `S` of integers `≥ 2` there are `A ≥ 0` and `X` with
  `exp (-A (1 + log T)) ≤ |Λ|` for every nonzero `Λ = ∑ u_i log i` with `|u_i| ≤ T / log 2` and
  `T ≥ X` (Baker's theorem in the form of input (b) of Article I,
  `I4Dispersa.External.Logs`).

The implications `ProviderStatement → SubspaceInterface → EvertseInterface` are proved below
(the first through the existing adapters of the formalization). The implication
`MatveevInterface → BakerInterface` is proved in `trust.CutMatveev`, because the adapter
`I4ExternalInputs.matveevQ_of_realQ` lives in a module that imports the provider.
-/

namespace CandidateTrust

open ArticleI ArticleI.Manuscript Real

/-- The statement proved by the subspace provider of project 11 (not used as an interface:
recorded to compare strengths). -/
def ProviderStatement : Prop := EffectiveSubspace.Statement

/-- CONDITIONAL interface: the rational `p`-adic subspace theorem (Schlickewei), as stated in
the formalization. Not proved here. -/
def SubspaceInterface : Prop := RationalPadicSubspaceTheorem

/-- CONDITIONAL interface: Evertse's Corollary 1 (input (a) of Article I), for every finite set
of primes and every number of summands. Not proved here. -/
def EvertseInterface : Prop :=
  ∀ (S : Alphabet), PrimeSet S → ∀ n : ℕ, PrimitiveBandFiniteness S (Fin n)

/-- CONDITIONAL interface: Matveev's bound, real case over `ℚ` (BMS 2006, Theorem 9.4, `D = 1`),
with `B` the actual maximum of the exponents. Not proved here. -/
def MatveevInterface : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (x : Fin n → ℚ), (∀ i, 0 < (x i : ℝ)) →
    ∀ (b : Fin n → ℤ) (A : Fin n → ℝ),
      (∀ i, Height.logHeight₁ (x i) ≤ A i ∧ |log (x i : ℝ)| ≤ A i ∧ 0.16 ≤ A i) →
    ∀ B : ℝ, (∀ i, |(b i : ℝ)| ≤ B) → (∃ i, |(b i : ℝ)| = B) →
    (∏ i, x i ^ b i) ≠ 1 →
    -((1.4 : ℝ) * 30^(n+3) * (n:ℝ)^(4.5:ℝ) * (1 + log B) * ∏ i, A i) <
      log |((∏ i, x i ^ b i : ℚ) : ℝ) - 1|

/-- CONDITIONAL interface: Baker's lower bound for linear forms in logarithms of integers
`≥ 2`, in the form `I4Dispersa.External.Logs` (input (b) of Article I). Not proved here. -/
def BakerInterface : Prop :=
  ∀ S : Finset ℕ, (∀ i ∈ S, 2 ≤ i) → ∃ A X : ℝ, 0 ≤ A ∧ I4Dispersa.External.Logs S A X

/-- The subspace interface gives the Evertse interface (the formalization's own proof, through
`primitiveBandFinitenessOfSubspace`). -/
theorem evertse_of_subspace (h : SubspaceInterface) : EvertseInterface :=
  fun S hs n => primitiveBandFinitenessOfSubspace h S hs n

/-- The provider's statement gives the subspace interface (the existing adapters). -/
theorem subspace_of_provider (h : ProviderStatement) : SubspaceInterface :=
  rationalPadicSubspaceOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace
      (normalizedOfEffectiveRationalPrimePlaces (overRationalsOfPublishedEffectiveSubspace h)))

/-- The interfaces are exactly the propositions of the formalization (no restatement drift). -/
theorem subspaceInterface_eq : SubspaceInterface = RationalPadicSubspaceTheorem := rfl

end CandidateTrust
