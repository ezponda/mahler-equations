import ArticleOne.I4DescensoMark

namespace I4Descenso
open NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K]

def completion (K : Type) [Field K] [NumberField K] : InfinitePlace K ⊕ FinitePlace K → Type
  | .inl _ => ℂ
  | .inr u => u.maximalIdeal.adicCompletion K

instance completionField (v : InfinitePlace K ⊕ FinitePlace K) : NormedField (completion K v) := by
  cases v <;> unfold completion <;> infer_instance

def completionEmbedding (v : InfinitePlace K ⊕ FinitePlace K) : K →+* completion K v := by
  cases v with
  | inl v => exact v.embedding
  | inr v => exact FinitePlace.embedding v.maximalIdeal

instance completionCharZero (v : InfinitePlace K ⊕ FinitePlace K) : CharZero (completion K v) :=
  charZero_of_injective_ringHom (completionEmbedding v).injective

end
end I4Descenso
