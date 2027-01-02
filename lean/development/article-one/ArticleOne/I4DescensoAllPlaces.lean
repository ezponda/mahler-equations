import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoFiniteCompletion
import ArticleOne.I4DescensoPlaceSpecialization

namespace I4Descenso
open ArticleI NumberField Mesh
open scoped Classical
noncomputable section

variable {K₀ : Type} [Field K₀] [NumberField K₀]

def evaluationField : Place K₀ → Type
  | .inl _ => ℂ
  | .inr v => FiniteEvaluationField v

instance evaluationFieldNormedField (v : Place K₀) : NormedField (evaluationField v) := by
  cases v <;> unfold evaluationField <;> infer_instance

instance evaluationFieldComplete (v : Place K₀) : CompleteSpace (evaluationField v) := by
  cases v <;> unfold evaluationField <;> infer_instance

instance completionComplete (v : Place K₀) : CompleteSpace (completion K₀ v) := by
  cases v <;> unfold completion <;> infer_instance

def evaluationInclusion (v : Place K₀) : completion K₀ v →+* evaluationField v := by
  cases v with
  | inl v => exact RingHom.id ℂ
  | inr v => exact finiteInclusion v

theorem norm_evaluationInclusion (v : Place K₀) (x : completion K₀ v) :
    ‖evaluationInclusion v x‖ = ‖x‖ := by
  cases v with
  | inl _ => rfl
  | inr v => exact norm_finiteInclusion v x

theorem norm_completionEmbedding (v : Place K₀) (α : K₀) :
    ‖completionEmbedding v α‖ = mag v α := by
  cases v with
  | inl v => exact InfinitePlace.norm_embedding_eq v α
  | inr v => exact FinitePlace.norm_embedding_eq v α

theorem evaluationEmbedding (v : Place K₀) (j : K₀ →+* ArticleI.K) :
    ∃ σ : ArticleI.K →+* evaluationField v,
      σ.comp j = (evaluationInclusion v).comp (completionEmbedding v) := by
  cases v with
  | inl v => exact extendCoefficientEmbedding j v.embedding
  | inr v => exact finiteCoefficientEmbedding v j

/-- The isometric realization of each base completion in its evaluation field.
At a complex place this can choose the desired orientation of the embedding. -/
structure PlaceRealization (K₀ : Type) [Field K₀] [NumberField K₀] where
  inclusion : (v : Place K₀) → completion K₀ v →+* evaluationField v
  norm_eq : ∀ v x, ‖inclusion v x‖ = ‖x‖

def defaultPlaceRealization : PlaceRealization K₀ :=
  ⟨evaluationInclusion,norm_evaluationInclusion⟩

theorem norm_evaluationPoint (r : PlaceRealization K₀) {v : Place K₀} {j : K₀ →+* ArticleI.K}
    {σ : ArticleI.K →+* evaluationField v}
    (restriction : σ.comp j = (r.inclusion v).comp (completionEmbedding v))
    (α : K₀) : ‖σ (j α)‖ = mag v α := by
  change ‖(σ.comp j) α‖ = _
  rw [restriction,RingHom.comp_apply,r.norm_eq,norm_completionEmbedding]

theorem evaluationOfAuxiliary (r : PlaceRealization K₀) {I : Type} {f : I → Series} (A : AuxiliaryModel f)
    {v : Place K₀} {j : K₀ →+* ArticleI.K} {σ : ArticleI.K →+* evaluationField v}
    (restriction : σ.comp j = (r.inclusion v).comp (completionEmbedding v))
    (α : K₀) (lt : mag v α < 1) (i : A.J) :
    Specialization.value σ (embeddedInput A.data i) (σ (j α)) =
      r.inclusion v (completedValue (input A.data.columns) α v i) := by
  let ψ := r.inclusion v
  have point : σ (j α) = ψ (completionEmbedding v α) :=
    DFunLike.congr_fun restriction α
  have terms (n : ℕ) : Specialization.term σ (embeddedInput A.data i) (σ (j α)) n =
      ψ (termAt (completionEmbedding v α) (input A.data.columns i) n) := by
    simp only [Specialization.term,embeddedInput,PowerSeries.coeff_map,termAt,point,
      map_mul,map_pow,map_ratCast]
    congr 1
    exact map_ratCast σ _
  have conv := Specialization.operatorConverges σ (A.solution i) (σ (j α))
    ((norm_evaluationPoint r restriction α).trans_lt lt)
  have summable : Summable (fun n => ‖termAt (completionEmbedding v α) (input A.data.columns i) n‖) := by
    simpa only [terms,r.norm_eq,ψ] using conv
  have iso : Isometry ψ := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact r.norm_eq v (x-y)
  have hs : HasSum (fun n => ψ (termAt (completionEmbedding v α) (input A.data.columns i) n))
      (ψ (completedValue (input A.data.columns) α v i)) :=
    summable.of_norm.hasSum.map ψ iso.continuous
  rw [← funext terms] at hs
  exact hs.tsum_eq

theorem rationalIndependenceInEvaluationField (r : PlaceRealization K₀) {I : Type} {f : I → Series} (A : AuxiliaryModel f)
    {v : Place K₀} {j : K₀ →+* ArticleI.K} {σ : ArticleI.K →+* evaluationField v}
    (restriction : σ.comp j = (r.inclusion v).comp (completionEmbedding v))
    (α : K₀) (lt : mag v α < 1)
    (ind : let _ := (completionEmbedding v).toAlgebra
           AlgebraicIndependent K₀ (completedValue (input A.data.columns) α v)) :
    let _ := charZero_of_injective_ringHom σ.injective
    AlgebraicIndependent ℚ (fun i => Specialization.value σ (embeddedInput A.data i) (σ (j α))) := by
  let _ := charZero_of_injective_ringHom σ.injective
  let _ := (completionEmbedding v).toAlgebra
  let _ : IsScalarTower ℚ K₀ (completion K₀ v) := IsScalarTower.of_algebraMap_eq fun q =>
    (map_ratCast (completionEmbedding v) q).symm
  have hr := ind.restrictScalars (algebraMap ℚ K₀).injective
  let ψ := r.inclusion v
  have tower : (algebraMap ℚ (evaluationField v)).comp (RingHom.id ℚ) =
      ψ.comp (algebraMap ℚ (completion K₀ v)) :=
    RingHom.ext fun q => (map_ratCast ψ q).symm
  have hi := hr.ringHom_of_comp_eq (RingHom.id ℚ) ψ Function.surjective_id ψ.injective tower
  have eq := funext (evaluationOfAuxiliary r A restriction α lt)
  rw [eq]
  exact hi

/-- One contracting place and its chosen coefficient embedding work for every finite
class-independent list. The hypothesis on the initial infinite place is the one
needed by the integer degree descent; the selected place can be finite. -/
theorem commonPlace [ExternalInput.Evertse] (r : PlaceRealization K₀) (j : K₀ →+* ArticleI.K) (α : K₀)
    (ne : α ≠ 0) (v₀ : InfinitePlace K₀) (initial : v₀ α < 1)
    (σ : (v : Place K₀) → ArticleI.K →+* evaluationField v)
    (restriction : ∀ v, (σ v).comp j = (r.inclusion v).comp (completionEmbedding v))
    (models : AuxiliarySupply) :
    ∃ v : Place K₀, mag v α < 1 ∧
      ∀ (I : Type) [Fintype I], Specialization.IndependenceFor (σ v) (j α) I := by
  let V := {v // v ∈ contractingList α ne}
  by_contra no
  have failure (w : V) : ∃ (I : Type) (_ : Fintype I) (f : I → Series),
      (∀ i, f i ∈ operatorSeries) ∧ LinearIndependent ArticleI.K (fun i => cl (f i)) ∧
      ¬ Specialization.IndependentAt (σ w.val)
        (fun i => Specialization.value (σ w.val) (f i) (σ w.val (j α))) := by
    by_contra success
    apply no
    refine ⟨w.val, (memContractingList ne w.val).mp w.property, ?_⟩
    intro I inst f mem li
    by_contra notIndependent
    exact success ⟨I,inst,f,mem,li,notIndependent⟩
  choose L inst f mem li dep using failure
  let _ : ∀ v, Fintype (L v) := inst
  let X := Σ v : V, L v
  let family : X → Series := fun x => f x.1 x.2
  obtain ⟨A⟩ := models X family (fun x => mem x.1 x.2)
  have contradict (v : Place K₀) (lt : mag v α < 1)
      (ai : let _ := charZero_of_injective_ringHom (σ v).injective
            AlgebraicIndependent ℚ (fun i => Specialization.value (σ v) (embeddedInput A.data i)
              (σ v (j α)))) : False := by
    let w : V := ⟨v,(memContractingList ne v).mpr lt⟩
    exact dep w (Specialization.auxiliaryAt (σ v) (f w) (embeddedInput A.data)
      (mem w) A.solution (li w) (fun i => A.spans ⟨w,i⟩) (j α)
        ((norm_evaluationPoint r (restriction v) α).trans_lt lt) ai)
  rcases isEmpty_or_nonempty A.J with empty|nonempty
  · have _ := charZero_of_injective_ringHom (σ (.inl v₀)).injective
    exact contradict (.inl v₀) initial
      (algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ (evaluationField (.inl v₀))).injective)
  · obtain ⟨v,lt,ind⟩ := rationalBandIndependence A.prime A.many A.data A.growth
      ne v₀ initial A.rational
    exact contradict v lt (rationalIndependenceInEvaluationField r A (restriction v) α lt ind)

theorem operatorCommonPlace [ExternalInput.Evertse] (j : K₀ →+* ArticleI.K) (α : K₀)
    (ne : α ≠ 0) (v₀ : InfinitePlace K₀) (initial : v₀ α < 1) :
    ∃ (v : Place K₀) (σ : ArticleI.K →+* evaluationField v),
      mag v α < 1 ∧ σ.comp j = (evaluationInclusion v).comp (completionEmbedding v) ∧
      ∀ (I : Type) [Fintype I], Specialization.IndependenceFor σ (j α) I := by
  choose σ restriction using fun v : Place K₀ => evaluationEmbedding v j
  obtain ⟨v,lt,all⟩ := commonPlace defaultPlaceRealization j α ne v₀ initial σ restriction auxiliarySupply
  exact ⟨v,σ v,lt,restriction v,all⟩

end
end I4Descenso
