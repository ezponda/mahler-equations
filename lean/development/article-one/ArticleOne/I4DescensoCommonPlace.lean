import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoOperatorRows
import Exact.AuxiliarySpan
import PrimitiveReduction

namespace I4Descenso
open ArticleI NumberField PowerSeries Mesh
open scoped Classical
noncomputable section

theorem evalSeries_embeddedInput {S : Alphabet} {J : Type} (A : Data S J)
    (σ : ArticleI.K →+* ℂ) (z : ℂ) (i : J) :
    Rotation.evalSeries σ (embeddedInput A i) z = valueAt z (input A.columns i) := by
  simp only [Rotation.evalSeries,embeddedInput,PowerSeries.coeff_map,valueAt,termAt]
  congr 1
  funext n
  congr 1
  exact map_ratCast σ _

structure AuxiliaryModel {I : Type} (f : I → Series) where
  S : Alphabet
  prime : PrimeSet S
  many : 2 ≤ S.card
  J : Type
  [finite : Fintype J]
  data : Data S J
  p : ℕ
  growth : data.WeightBound p
  rational : RationalBands.representedWeights S prime data.kind data.c
  spans : ∀ i, ArticleI.cl (f i) ∈ Submodule.span ArticleI.K
    (Set.range (fun j => ArticleI.cl (embeddedInput data j)))

attribute [instance] AuxiliaryModel.finite

theorem AuxiliaryModel.solution {I : Type} {f : I → Series} (A : AuxiliaryModel f)
    (j : A.J) : embeddedInput A.data j ∈ operatorSeries :=
  ⟨A.S,inputSolution A.prime A.data A.rational j⟩

def AuxiliarySupply :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, f i ∈ operatorSeries) →
    Nonempty (AuxiliaryModel f)

theorem class_eq : (Rotation.cl : Series →ₗ[ArticleI.K] Rotation.Classes ArticleI.K) =
    ArticleI.cl := rfl

theorem auxiliaryAt {I J : Type} [Fintype J] (f : I → Series) (g : J → Series)
    (fmem : ∀ i, f i ∈ operatorSeries) (gmem : ∀ j, g j ∈ operatorSeries)
    (li : LinearIndependent ArticleI.K (fun i => ArticleI.cl (f i)))
    (inside : ∀ i, ArticleI.cl (f i) ∈ Submodule.span ArticleI.K
      (Set.range (fun j => ArticleI.cl (g j))))
    (σ : ArticleI.K →+* ℂ) (z : ArticleI.K) (lt : ‖embed z‖ < 1)
    (ind : AlgebraicIndependent ℚ (fun j => Rotation.evalSeries σ (g j) (embed z))) :
    Rotation.independentAt σ (fun i => Rotation.evalSeries σ (f i) (embed z)) := by
  let _ : IsAlgClosed ArticleI.K := (IsAlgClosed.algebraicClosure_eq_bot_iff ArticleI.K ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
  let τ := Rotation.relabel embed σ
  have relabel : embed.comp τ.toRingHom = σ := Rotation.relabel_comp embed σ
  let F' := fun i => PowerSeries.map τ.toRingHom (f i)
  let G' := fun j => PowerSeries.map τ.toRingHom (g j)
  have fval : Values F' z (fun i => Rotation.evalSeries σ (f i) (embed z)) := by
    intro i
    obtain ⟨S,sol⟩ := mapOperatorSeries τ (fmem i)
    have h := (converges sol (embed z) lt).of_norm.hasSum
    change HasSum (term (F' i) (embed z)) (Rotation.evalSeries σ (f i) (embed z))
    have value := Rotation.evalSeries_map embed τ.toRingHom (f i) (embed z)
    rw [relabel] at value
    rw [← value]
    exact h
  have gval : Values G' z (fun j => Rotation.evalSeries σ (g j) (embed z)) := by
    intro i
    obtain ⟨S,sol⟩ := mapOperatorSeries τ (gmem i)
    have h := (converges sol (embed z) lt).of_norm.hasSum
    change HasSum (term (G' i) (embed z)) (Rotation.evalSeries σ (g i) (embed z))
    have value := Rotation.evalSeries_map embed τ.toRingHom (g i) (embed z)
    rw [relabel] at value
    rw [← value]
    exact h
  have li' : LinearIndependent ArticleI.K (ArticleI.cl ∘ F') :=
    Rotation.mapIndependent τ f li
  have inside' (i) : ArticleI.cl (F' i) ∈ Submodule.span ArticleI.K (Set.range (ArticleI.cl ∘ G')) := by
    obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ArticleI.K).mp (inside i)
    apply (Submodule.mem_span_range_iff_exists_fun ArticleI.K).mpr
    refine ⟨fun j => τ (c j),?_⟩
    have mapped := congrArg (Rotation.mapClass τ.toRingHom) eq
    change Rotation.mapClass τ.toRingHom (∑ j, c j • Rotation.cl (g j)) =
      Rotation.mapClass τ.toRingHom (Rotation.cl (f i)) at mapped
    rw [map_sum] at mapped
    simp only [(Rotation.mapClass τ.toRingHom).map_smulₛₗ, Rotation.mapClass_apply] at mapped
    exact mapped
  have indep := auxiliarySpan fval gval li' inside' ind
  have atEmbed : Rotation.independentAt embed _ := (Rotation.independentAt_iff embed _).mpr indep
  have out := (Rotation.independentAt_coefficients embed τ _).mpr atEmbed
  rwa [relabel] at out

section Marked

variable {K₀ : Type} [Field K₀] [NumberField K₀]

/-- The diagonal argument when every contracting place is infinite. -/
theorem commonInfinitePlace [ExternalInput.Evertse] (j : K₀ →+* ArticleI.K) (α : K₀)
    (ne : α ≠ 0) (v₀ : InfinitePlace K₀) (initial : v₀ α < 1)
    (noFinite : ∀ v : FinitePlace K₀, 1 ≤ v α)
    (σ : InfinitePlace K₀ → ArticleI.K →+* ℂ)
    (restriction : ∀ v, (σ v).comp j = v.embedding)
    (models : AuxiliarySupply) :
    ∃ v : InfinitePlace K₀, v α < 1 ∧
      ∀ (I : Type) [Fintype I], Rotation.IndependenceFor (I := I) operatorSeries (σ v) (σ v (j α)) := by
  let V := {v : InfinitePlace K₀ // v α < 1}
  by_contra no
  have failure (v : V) : ∃ (I : Type) (_ : Fintype I) (f : I → Series),
      (∀ i, f i ∈ operatorSeries) ∧ LinearIndependent ArticleI.K (fun i => ArticleI.cl (f i)) ∧
      ¬ Rotation.independentAt (σ v.val) (fun i => Rotation.evalSeries (σ v.val) (f i) (σ v.val (j α))) := by
    by_contra success
    apply no
    refine ⟨v.val,v.property,?_⟩
    intro I inst f mem li
    by_contra notIndependent
    exact success ⟨I,inst,f,mem,li,notIndependent⟩
  choose L inst f mem li dep using failure
  let _ : ∀ v, Fintype (L v) := inst
  let X := Σ v : V, L v
  let family : X → Series := fun x => f x.1 x.2
  obtain ⟨A⟩ := models X family (fun x => mem x.1 x.2)
  rcases isEmpty_or_nonempty A.J with empty|nonempty
  · let w : V := ⟨v₀,initial⟩
    let z : ArticleI.K := Rotation.algebraicEmbedding v₀.embedding α
    have read : embed z = v₀.embedding α := rfl
    have equiv : σ v₀ (j α) = v₀.embedding α := DFunLike.congr_fun (restriction v₀) α
    have ai : AlgebraicIndependent ℚ
        (fun i => Rotation.evalSeries (σ v₀) (embeddedInput A.data i) (embed z)) :=
      algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ ℂ).injective
    have good := auxiliaryAt (f w) (embeddedInput A.data) (mem w) A.solution (li w)
      (fun i => A.spans ⟨w,i⟩) (σ v₀) z (by rwa [read,InfinitePlace.norm_embedding_eq]) ai
    apply dep w
    rw [read,← equiv] at good
    exact good
  · obtain ⟨place,lt,ind⟩ := rationalBandIndependence A.prime A.many A.data A.growth
      ne v₀ initial A.rational
    cases place with
    | inr v => exact (not_lt_of_ge (noFinite v) lt).elim
    | inl v =>
      let w : V := ⟨v,lt⟩
      let z : ArticleI.K := Rotation.algebraicEmbedding v.embedding α
      have read : embed z = v.embedding α := rfl
      have equiv : σ v (j α) = v.embedding α := DFunLike.congr_fun (restriction v) α
      let _ : Algebra K₀ ℂ := v.embedding.toAlgebra
      let _ : IsScalarTower ℚ K₀ ℂ := IsScalarTower.of_algebraMap_eq fun q =>
        (map_ratCast v.embedding q).symm
      have ind' : AlgebraicIndependent K₀
          (fun i => valueAt (v.embedding α) (input A.data.columns i)) := ind
      have rationalInd := ind'.restrictScalars (algebraMap ℚ K₀).injective
      have ai : AlgebraicIndependent ℚ
          (fun i => Rotation.evalSeries (σ v) (embeddedInput A.data i) (embed z)) := by
        simpa only [evalSeries_embeddedInput,read] using rationalInd
      have good := auxiliaryAt (f w) (embeddedInput A.data) (mem w) A.solution (li w)
        (fun i => A.spans ⟨w,i⟩) (σ v) z (by rwa [read,InfinitePlace.norm_embedding_eq]) ai
      apply dep w
      rw [read,← equiv] at good
      exact good

theorem commonMarkedPlace [ExternalInput.Evertse] (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ)
    (ι : ArticleI.K →+* ℂ) (mark : Mark.Condition (ι.comp j) α e)
    (σ : InfinitePlace K₀ → ArticleI.K →+* ℂ)
    (restriction : ∀ v, (σ v).comp j = v.embedding)
    (models : AuxiliarySupply) :
    ∃ v : InfinitePlace K₀, v α < 1 ∧
      ∀ (I : Type) [Fintype I], Rotation.IndependenceFor (I := I) operatorSeries (σ v) (σ v (j α)) :=
  commonInfinitePlace j α mark.ne_zero (InfinitePlace.mk (ι.comp j)) mark.inside.2
    mark.finite σ restriction models

theorem independenceAtMarked [ExternalInput.Evertse] (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ)
    (ι : ArticleI.K →+* ℂ) (mark : Mark.Condition (ι.comp j) α e)
    (σ : InfinitePlace K₀ → ArticleI.K →+* ℂ)
    (restriction : ∀ v, (σ v).comp j = v.embedding)
    (models : AuxiliarySupply) (I : Type) [Fintype I] :
    Rotation.IndependenceFor (I := I) operatorSeries ι (ι (j α)) := by
  obtain ⟨v,hv,common⟩ := commonMarkedPlace j α e ι mark σ restriction models
  exact operatorMarkedFromPlaces j α e ι mark ⟨.inl v,hv,σ v,restriction v,common I⟩

theorem extendComplexEmbedding (j : K₀ →+* ArticleI.K) (φ : K₀ →+* ℂ) :
    ∃ σ : ArticleI.K →+* ℂ, σ.comp j = φ := by
  let _ := j.toAlgebra
  let _ := φ.toAlgebra
  let _ : IsScalarTower ℚ K₀ ArticleI.K := IsScalarTower.of_algebraMap_eq fun q =>
    (map_ratCast j q).symm
  let _ : Algebra.IsAlgebraic K₀ ArticleI.K :=
    ⟨fun x => ((Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top (A := K₀)).isAlgebraic⟩
  let σ : ArticleI.K →ₐ[K₀] ℂ := IsAlgClosed.lift
  exact ⟨σ.toRingHom,RingHom.ext fun x => σ.commutes x⟩

theorem independenceAtMarkedOfModels [ExternalInput.Evertse] (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ)
    (ι : ArticleI.K →+* ℂ) (mark : Mark.Condition (ι.comp j) α e)
    (models : AuxiliarySupply) (I : Type) [Fintype I] :
    Rotation.IndependenceFor (I := I) operatorSeries ι (ι (j α)) := by
  choose σ restriction using fun v : InfinitePlace K₀ => extendComplexEmbedding j v.embedding
  exact independenceAtMarked j α e ι mark σ restriction models I

end Marked

end
end I4Descenso
