import Core.Return164
namespace II166
open MvPolynomial
def KDense {I Ω : Type} [Field Ω] (f : (I → Ω) → (I → Ω)) :=
  ∀ P : MvPolynomial I Ω, (∀ x ∈ {y | ∃ n : ℕ, 0 < n ∧ f^[n] y = 0}, eval x P = 0) → P = 0
end II166
