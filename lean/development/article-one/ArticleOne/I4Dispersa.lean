import ArticleIFrozen
noncomputable section
namespace I4Dispersa
open ArticleI
def Pure (S : Alphabet) (f : Series) : Prop :=
  ∃ D N : MvPolynomial S K, D.coeff 0 ≠ 0 ∧
    applyOp S D f = applyOp S N PowerSeries.X

def PureTarget : Prop :=
  ∀ (S : Alphabet), PrimeSet S → ∀ α, InDisc α →
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, Pure S (f i)) →
    ArticleI.Specializes f α
end I4Dispersa
