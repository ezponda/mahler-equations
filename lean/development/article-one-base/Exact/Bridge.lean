import Exact.Rational

/-! Derivation of the two conclusions for arbitrary lists from independence
on subfamilies. The arithmetic hypothesis is isolated in IndependentAt. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
variable {ι κ : Type}

theorem independentDegree {F E : Type} [Field F] [Field E] [Algebra F E] [Fintype κ] {x : κ → E} (h : AlgebraicIndependent F x) :
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range x)) = (Fintype.card κ : Cardinal) := by
  rw [← trdeg_add_eq F (Algebra.adjoin F (Set.range x)),trdeg_eq_zero (R := ↥(Algebra.adjoin F (Set.range x))),add_zero,
    ← h.aevalEquiv.trdeg_eq,MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fintype]

/-- A direct kernel argument using a polynomial map onto the free coordinates. -/
theorem kernelViaSublist (I : Ideal (MvPolynomial ι K)) (y : ι → ℂ) (a : κ → ι)
    (indep : AlgebraicIndependent K (y ∘ a))
    (kills : I ≤ RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] ℂ).toRingHom)
    (reduce : ∀ i, ∃ q : MvPolynomial κ K, X i - rename a q ∈ I) :
    RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] ℂ).toRingHom = I := by
  choose q hq using reduce
  let m := Ideal.Quotient.mkₐ K I
  have E : m = (m.comp (rename a)).comp (aeval q) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X]
    exact Ideal.Quotient.eq.mpr (hq i)
  apply le_antisymm _ kills
  intro p hp
  have e : p - rename a (aeval q p) ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun E p)
  have he := RingHom.mem_ker.mp (kills e)
  change aeval y (p - rename a (aeval q p)) = (0 : ℂ) at he
  have ep : aeval y p = (0 : ℂ) := RingHom.mem_ker.mp hp
  rw [map_sub,ep,aeval_rename,zero_sub,neg_eq_zero] at he
  have zero := (algebraicIndependent_iff_injective_aeval.mp indep) (he.trans (map_zero _).symm)
  simpa only [zero,map_zero,sub_zero] using e

variable [Fintype ι] [Fintype κ] {f : ι → Series} {α : K} {y : ι → ℂ}

theorem killsGenerators (v : Values f α y) :
    Ideal.span (generators f α) ≤ RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] ℂ).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨c,k,h,rfl⟩
  apply RingHom.mem_ker.mpr
  change aeval y (affine c k) = (0 : ℂ)
  simp only [affine,map_sub,map_sum,map_mul,aeval_C,aeval_X,sub_eq_zero]
  exact regularSum h (linearSum v c)

open Classical in
def residual (i : ι) (a : κ → ι) (c : κ → K) (j : ι) : K :=
  (if i = j then 1 else 0) - ∑ l, if a l = j then c l else 0

theorem residualSum {M : Type} [AddCommGroup M] [Module K M] (z : ι → M)
    (i : ι) (a : κ → ι) (c : κ → K) :
    ∑ j, residual i a c j • z j = z i - ∑ l, c l • z (a l) := by
  classical
  simp only [residual,sub_smul,Finset.sum_smul,Finset.sum_sub_distrib,ite_smul,one_smul,zero_smul]
  rw [Finset.sum_comm (s := Finset.univ (α := ι)) (t := Finset.univ (α := κ))]
  simp

theorem basisReduction (v : Values f α y) (a : κ → ι)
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
  obtain ⟨k,hk⟩ := regularAt hr (linearSum v _)
  let q : MvPolynomial κ K := (∑ l, C (c l) * X l) + C k
  refine ⟨q,Ideal.subset_span ⟨residual i a c,k,hk,?_⟩⟩
  have he := residualSum (fun j => (X j : MvPolynomial ι K)) i a c
  simp only [Algebra.smul_def,algebraMap_eq] at he
  simp only [affine,he,q,map_add,map_sum,map_mul,rename_C,rename_X]
  ring

theorem fieldReduction (v : Values f α y) (a : κ → ι)
    (span : Submodule.span K (Set.range ((cl ∘ f) ∘ a)) =
      Submodule.span K (Set.range (cl ∘ f))) :
    IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range (y ∘ a)) := by
  let F := IntermediateField.adjoin K (Set.range (y ∘ a))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨q,hq⟩ := basisReduction v a span i
    have e := RingHom.mem_ker.mp (killsGenerators v hq)
    change aeval y (X i - rename a q) = (0 : ℂ) at e
    rw [map_sub,aeval_X,aeval_rename,sub_eq_zero] at e
    change y i ∈ F
    rw [e]
    let t : κ → F := fun l => ⟨y (a l),IntermediateField.subset_adjoin K _ ⟨l,rfl⟩⟩
    have eq : F.val.comp (aeval t) = (aeval (y ∘ a) : MvPolynomial κ K →ₐ[K] ℂ) := by
      apply algHom_ext
      intro l
      rw [AlgHom.comp_apply,aeval_X,aeval_X]
      rfl
    rw [← eq]
    exact (aeval t q).property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨a j,rfl⟩

theorem bridge {S : Alphabet} (ind : IndependentAt S α)
    (hf : ∀ i, SolutionOn S (f i)) (v : Values f α y) : RankAndIdeal f α y := by
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' K (cl ∘ f)
  let : Fintype J := Fintype.ofInjective a inj
  have ai : AlgebraicIndependent K (y ∘ a) :=
    ind J (f ∘ a) (fun j => hf _) li _ (fun j => v _)
  constructor
  · rw [fieldReduction v a span,independentDegree ai,classRank,← span,finrank_span_eq_card li]
  · exact kernelViaSublist _ y a ai (killsGenerators v) (basisReduction v a span)

theorem atPointOfIndependent {S : Alphabet} {α : K} (ha : InDisc α)
    (conv : ∀ f, SolutionOn S f → Converges f)
    (ind : IndependentAt S α) : AtPoint S α := by
  intro I inst f hf
  have h : ∀ i, Converges (f i) := fun i => conv _ (hf i)
  let y := fun i => ∑' n, term (f i) (embed α) n
  have v : Values f α y := fun i => (h i _ ha.2).of_norm.hasSum
  exact ⟨h,y,v,bridge ind hf v⟩
end ArticleI
