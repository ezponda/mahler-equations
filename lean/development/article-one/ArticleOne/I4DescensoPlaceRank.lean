import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoAllPlaces
import Exact.Bridge

namespace I4Descenso.Specialization
open ArticleI MvPolynomial
open scoped Classical
noncomputable section

variable {ι κ : Type}
variable {E : Type} [NormedField E] [CompleteSpace E]
variable [Algebra ArticleI.K E] in
omit [CompleteSpace E] in
theorem kernelViaSublist (I : Ideal (MvPolynomial ι K)) (y : ι → E) (a : κ → ι)
    (indep : AlgebraicIndependent K (y ∘ a))
    (kills : I ≤ RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] E).toRingHom)
    (reduce : ∀ i, ∃ q : MvPolynomial κ K, X i - rename a q ∈ I) :
    RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] E).toRingHom = I := by
  choose q hq using reduce
  let m := Ideal.Quotient.mkₐ K I
  have hreduce : m = (m.comp (rename a)).comp (aeval q) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X]
    exact Ideal.Quotient.eq.mpr (hq i)
  apply le_antisymm _ kills
  intro p hp
  have e : p - rename a (aeval q p) ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun hreduce p)
  have he := RingHom.mem_ker.mp (kills e)
  change aeval y (p - rename a (aeval q p)) = (0 : E) at he
  have ep : aeval y p = (0 : E) := RingHom.mem_ker.mp hp
  rw [map_sub,ep,aeval_rename,zero_sub,neg_eq_zero] at he
  have zero := (algebraicIndependent_iff_injective_aeval.mp indep) (he.trans (map_zero _).symm)
  simpa only [zero,map_zero,sub_zero] using e

variable [Fintype ι] [Fintype κ] {f : ι → Series} {α : K} {y : ι → E}

section Coefficients
variable (σ : ArticleI.K →+* E)

theorem killsGenerators
    (v : ∀ i, HasSum (term σ (f i) (σ α)) (y i))
    (conv : ∀ c : ι → K, Summable (fun n => ‖term σ (∑ i, c i • f i) (σ α) n‖)) :
    let _ := σ.toAlgebra
    Ideal.span (generators f α) ≤ RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] E).toRingHom := by
  let _ := σ.toAlgebra
  apply Ideal.span_le.mpr
  rintro _ ⟨c,k,h,rfl⟩
  apply RingHom.mem_ker.mpr
  change aeval y (ArticleI.affine c k) = (0 : E)
  simp only [ArticleI.affine,map_sub,map_sum,map_mul,aeval_C,aeval_X,sub_eq_zero]
  exact regularSum σ h (linearSum σ v c) (conv c)

theorem basisReduction
    (v : ∀ i, HasSum (term σ (f i) (σ α)) (y i))
    (conv : ∀ c : ι → K, Summable (fun n => ‖term σ (∑ i, c i • f i) (σ α) n‖)) (a : κ → ι)
    (span : Submodule.span K (Set.range ((cl ∘ f) ∘ a)) =
      Submodule.span K (Set.range (cl ∘ f))) (i : ι) :
    ∃ q : MvPolynomial κ K, X i - rename a q ∈ Ideal.span (generators f α) := by
  have mem : cl (f i) ∈ Submodule.span K (Set.range ((cl ∘ f) ∘ a)) := by
    rw [span]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp mem
  have hr : ∑ j, residual i a c j • f j ∈ rational := by
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl _ = 0
    rw [map_sum]
    simp only [map_smul]
    rw [residualSum (fun j => cl (f j)) i a c]
    exact sub_eq_zero.mpr hc.symm
  obtain ⟨k,hk⟩ := regularAt σ hr (linearSum σ v _) (conv _)
  let q : MvPolynomial κ K := (∑ l, C (c l) * X l) + C k
  refine ⟨q,Ideal.subset_span ⟨residual i a c,k,hk,?_⟩⟩
  have he := residualSum (fun j => (X j : MvPolynomial ι K)) i a c
  simp only [Algebra.smul_def,algebraMap_eq] at he
  simp only [ArticleI.affine,he,q,map_add,map_sum,map_mul,rename_C,rename_X]
  ring

theorem fieldReduction
    (v : ∀ i, HasSum (term σ (f i) (σ α)) (y i))
    (conv : ∀ c : ι → K, Summable (fun n => ‖term σ (∑ i, c i • f i) (σ α) n‖)) (a : κ → ι)
    (span : Submodule.span K (Set.range ((cl ∘ f) ∘ a)) =
      Submodule.span K (Set.range (cl ∘ f))) :
    let _ := σ.toAlgebra
    IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range (y ∘ a)) := by
  let _ := σ.toAlgebra
  let F := IntermediateField.adjoin K (Set.range (y ∘ a))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨q,hq⟩ := basisReduction σ v conv a span i
    have e := RingHom.mem_ker.mp (killsGenerators σ v conv hq)
    change aeval y (X i - rename a q) = (0 : E) at e
    rw [map_sub,aeval_X,aeval_rename,sub_eq_zero] at e
    change y i ∈ F
    rw [e]
    let t : κ → F := fun l => ⟨y (a l),IntermediateField.subset_adjoin K _ ⟨l,rfl⟩⟩
    have eq : F.val.comp (aeval t) = (aeval (y ∘ a) : MvPolynomial κ K →ₐ[K] E) := by
      apply algHom_ext
      intro l
      rw [AlgHom.comp_apply,aeval_X,aeval_X]
      rfl
    rw [← eq]
    exact (aeval t q).property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨a j,rfl⟩

end Coefficients

def RankAndIdeal (σ : ArticleI.K →+* E) (f : ι → Series) (α : K) (y : ι → E) : Prop :=
  let _ := σ.toAlgebra
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (classRank f : Cardinal) ∧
  RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] E).toRingHom = Ideal.span (generators f α)

theorem rankAndIdeal (σ : ArticleI.K →+* E) (f : ι → Series) (fmem : ∀ i, f i ∈ operatorSeries)
    (α : K) (lt : ‖σ α‖ < 1)
    (ind : ∀ (I : Type) [Fintype I], IndependenceFor σ α I) :
    RankAndIdeal σ f α (fun i => value σ (f i) (σ α)) := by
  let _ := σ.toAlgebra
  let y i := value σ (f i) (σ α)
  have v (i : ι) : HasSum (term σ (f i) (σ α)) (y i) :=
    (operatorConverges σ (fmem i) _ lt).of_norm.hasSum
  have conv (c : ι → K) : Summable (fun n => ‖term σ (∑ i, c i • f i) (σ α) n‖) :=
    operatorConverges σ (show (∑ i, c i • f i) ∈ operatorSpace from
      operatorSpace.sum_mem fun i _ => operatorSpace.smul_mem (c i) (fmem i)) _ lt
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' K (cl ∘ f)
  let : Fintype J := Fintype.ofInjective a inj
  have ai : AlgebraicIndependent K (y ∘ a) := ind J (f ∘ a) (fun j => fmem _) li
  change _ ∧ RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] E).toRingHom = _
  constructor
  · rw [fieldReduction σ v conv a span, independentDegree ai, classRank, ← span, finrank_span_eq_card li]
  · exact kernelViaSublist _ y a ai (killsGenerators σ v conv) (basisReduction σ v conv a span)

end
end I4Descenso.Specialization

namespace I4Descenso
open ArticleI NumberField
noncomputable section

variable {K₀ : Type} [Field K₀] [NumberField K₀]

/-- Part 3 of Rank, with coefficient embeddings given before the choice of place. -/
theorem rankAtCommonPlace [ExternalInput.Evertse] (r : PlaceRealization K₀) (j : K₀ →+* ArticleI.K) (α : K₀)
    (ne : α ≠ 0) (v₀ : InfinitePlace K₀) (initial : v₀ α < 1)
    (σ : (v : Place K₀) → ArticleI.K →+* evaluationField v)
    (restriction : ∀ v, (σ v).comp j = (r.inclusion v).comp (completionEmbedding v)) :
    ∃ v : Place K₀, mag v α < 1 ∧
      ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, f i ∈ operatorSeries) →
        (∀ i, Specialization.Converges (σ v) (f i)) ∧
        Specialization.RankAndIdeal (σ v) f (j α)
          (fun i => Specialization.value (σ v) (f i) (σ v (j α))) := by
  obtain ⟨v,lt,ind⟩ := commonPlace r j α ne v₀ initial σ restriction auxiliarySupply
  refine ⟨v,lt,fun I _ f fmem => ⟨fun i => Specialization.operatorConverges (σ v) (fmem i),?_⟩⟩
  exact Specialization.rankAndIdeal (σ v) f fmem (j α)
    ((norm_evaluationPoint r (restriction v) α).trans_lt lt) ind

end
end I4Descenso
