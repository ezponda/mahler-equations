import trust.Thin92
import ArticleOne.I4DescensoEv

/-!
# Theorem `thin` (b) of Article I with the imported subspace theorem

The stable layer proves input (a) of Article I (Evertse's corollary) from the effective subspace
theorem of project 11 (`I4Descenso.arithmetic`). This module composes that proof with
`CandidateTrust.Thin92.thin_of_evertse`. The result has no hypothesis, but it REACHES THE IMPORTED
PROVIDER, which nobody in this project has reviewed. It is kept apart from every other module of the
layer; the version to cite is `thin_of_evertse`, conditional on the published statement.
-/

namespace CandidateTrust.Thin92Provider

/-- **Theorem 9.2**, through the imported provider of the subspace theorem. -/
theorem thin_provider : CandidateI.Thin.Final.Theorem92 :=
  CandidateTrust.Thin92.thin_of_evertse
    (CandidateTrust.evertse_of_subspace I4Descenso.arithmetic)

end CandidateTrust.Thin92Provider
