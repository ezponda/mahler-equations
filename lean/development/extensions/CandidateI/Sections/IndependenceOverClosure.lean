import ArticleOne.I4DescensoCompletion
import ArticleOne.I4DescensoMarkedEndpoint

/-!
# Article I, Theorem 10.1 (`descent`): "algebraically independent over the embedded `K`"

The formal theorem (`I4Descenso.bandIndependence`) has independence over a number field `E` that contains `α`. The article has it over the
field `K` of all algebraic numbers. The two are equivalent, because `K` is algebraic over `E`.
-/

set_option autoImplicit false
open NumberField I4Descenso

namespace CandidateI.Sections

/-- Let `v` be a place of a number field `E`, `Ω` a field with an embedding `j` of the completion `E_v` (for example `ℂ_v`) and an embedding
`σ` of the algebraic numbers that extends `E → E_v → Ω`. A family of `E_v` that is algebraically independent over `E` is so in `Ω` over the
embedded field of algebraic numbers. -/
theorem independent_over_closure {E : Type} [Field E] [NumberField E] (v : InfinitePlace E ⊕ FinitePlace E) {Ω : Type*} [Field Ω]
    (j : completion E v →+* Ω) (σ : ArticleI.K →+* Ω) (e : E →+* ArticleI.K) (compatible : j.comp (completionEmbedding v) = σ.comp e)
    {ι : Type*} {y : ι → completion E v}
    (ind : let _ := (completionEmbedding v).toAlgebra; AlgebraicIndependent E y) :
    let _ := σ.toAlgebra; AlgebraicIndependent ArticleI.K (fun i => j (y i)) := by
  let a₁ := (completionEmbedding v).toAlgebra
  let a₂ := j.toAlgebra
  let a₃ := (j.comp (completionEmbedding v)).toAlgebra
  let a₄ := σ.toAlgebra
  let a₅ := e.toAlgebra
  have : IsScalarTower E (completion E v) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E ArticleI.K Ω := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun compatible x
  have : IsScalarTower ℚ E ArticleI.K := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast, eq_ratCast]; exact (map_ratCast e q).symm
  have : Algebra.IsAlgebraic E ArticleI.K := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  have h : AlgebraicIndependent E (fun i => j (y i)) :=
    AlgebraicIndependent.map' (f := IsScalarTower.toAlgHom E (completion E v) Ω) ind j.injective
  exact h.extendScalars ArticleI.K

end CandidateI.Sections
