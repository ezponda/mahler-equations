import trust.Steps95
import ArticleOne.I4DescensoEv

/-!
# Corollary 9.5 (`steps`) (b) of Article I with the imported subspace theorem

The stable layer proves input (a) of Article I (Evertse's corollary) from the effective subspace
theorem of project 11 (`I4Descenso.arithmetic`). This module composes that proof with
`CandidateTrust.Steps95`, as `trust.Thin92Provider` does for Theorem 9.2. The results have no
hypothesis, but they REACH THE IMPORTED PROVIDER, which nobody in this project has reviewed. The
versions to cite are `CandidateTrust.Steps95.steps_of_evertse` and `steps_euler_of_evertse`,
conditional on the published statement.
-/

namespace CandidateTrust.Steps95Provider

/-- **Corollary 9.5 (b)**, for the list `F_{l_i}(z^{n_i})`, through the imported provider. -/
theorem steps_provider {m : ℕ} :
    type_of% (@CandidateTrust.Steps95.steps_of_evertse
      (CandidateTrust.evertse_of_subspace I4Descenso.arithmetic) m) :=
  @CandidateTrust.Steps95.steps_of_evertse
    (CandidateTrust.evertse_of_subspace I4Descenso.arithmetic) m

/-- **Corollary 9.5 (b)**, for the list `(θ^{j_i} F_{l_i})(z^{n_i})`, through the imported
provider. -/
theorem steps_euler_provider {m : ℕ} :
    type_of% (@CandidateTrust.Steps95.steps_euler_of_evertse
      (CandidateTrust.evertse_of_subspace I4Descenso.arithmetic) m) :=
  @CandidateTrust.Steps95.steps_euler_of_evertse
    (CandidateTrust.evertse_of_subspace I4Descenso.arithmetic) m

end CandidateTrust.Steps95Provider
