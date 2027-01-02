import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseMain

noncomputable section
namespace I4Base.Operators
open ArticleI ArticleI.Manuscript MvPolynomial
open scoped Classical
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

def embeddedGenerators {E : Type} [Field E] (σ : K →+* E)
    (A : I → L → RowRing S) (y : I → E) : Set (MvPolynomial I K) :=
  {P | ∃ c : I → K, (∀ j, (∑ i, c i • A i j) ∈ polynomialRows S) ∧
    ∃ k : K, σ k = ∑ i, σ (c i) * y i ∧ P = affine c k}

open I4Descenso in
theorem rankAtEmbedding {E : Type} [NormedField E] [CompleteSpace E] (σ : K →+* E)
    (hs : PrimeSet S) (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    (α : K) (lt : ‖σ α‖ < 1)
    (ind : ∀ (J : Type) [Fintype J], Specialization.IndependenceFor σ α J) :
    let _ := σ.toAlgebra
    let y := fun i => Specialization.value σ (action hs (A i)) (σ α)
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (classRank A : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] E).toRingHom =
        Ideal.span (embeddedGenerators σ A y) := by
  let _ := σ.toAlgebra
  let f := fun i => action hs (A i)
  have fmem (i : I) : f i ∈ I4Descenso.operatorSeries := ⟨S,solutions hs A reg i⟩
  obtain ⟨J,inst,⟨B⟩⟩ := Disc.articlePresentation f (fun i => converges (solutions hs A reg i))
  let y := fun i => Specialization.value σ (f i) (σ α)
  let g := y ∘ B.a
  have ig : AlgebraicIndependent K g := ind J (f ∘ B.a) (fun j => fmem (B.a j)) B.independent
  have vals (i : I) : HasSum (Specialization.term σ (f i) (σ α)) (y i) :=
    (Specialization.operatorConverges σ (fmem i) _ lt).of_norm.hasSum
  have residual (i : I) :
      ∃ k : K, y i - ∑ j, σ (B.M i j) * g j = σ k := by
    let r := f i - ∑ j, B.M i j • f (B.a j)
    have hr : r ∈ rational := by
      apply (Submodule.Quotient.mk_eq_zero rational).mp
      change rational.mkQ (f i - ∑ j, B.M i j • f (B.a j)) = 0
      simp only [map_sub,map_sum,map_smul,B.coordinates,sub_self]
    have hmem : r ∈ operatorSpace := operatorSpace.sub_mem (fmem i)
      (operatorSpace.sum_mem fun j _ => operatorSpace.smul_mem (B.M i j) (fmem (B.a j)))
    have conv := Specialization.operatorConverges σ (show r ∈ I4Descenso.operatorSeries from hmem) (σ α) lt
    have eq (n : ℕ) : Specialization.term σ r (σ α) n =
        Specialization.term σ (f i) (σ α) n -
          Specialization.term σ (∑ j, B.M i j • f (B.a j)) (σ α) n := by
      simp only [r,Specialization.term,map_sub,sub_mul]
    have hsum : HasSum (Specialization.term σ r (σ α)) (y i - ∑ j, σ (B.M i j) * g j) :=
      (funext eq).symm ▸ ((vals i).sub (Specialization.linearSum σ (fun j => vals (B.a j)) (B.M i)))
    obtain ⟨k,hk⟩ := Specialization.rationalValue σ hr conv
    exact ⟨k,hsum.tsum_eq.symm.trans hk⟩
  choose b bval using residual
  have affineEq (i : I) : y i = σ (b i) + ∑ j, σ (B.M i j) * g j :=
    sub_eq_iff_eq_add.mp (bval i)
  have hIdeal := Functional.ideal B.a B.M b B.rows g ig y (by
    intro i
    change y i = σ (b i) + ∑ j, σ (B.M i j) * g j
    exact affineEq i)
  have rankEq : IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range g) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      rw [affineEq]
      let F := IntermediateField.adjoin K (Set.range g)
      exact F.add_mem (F.algebraMap_mem _) (F.sum_mem fun j _ =>
        F.mul_mem (F.algebraMap_mem _) (IntermediateField.subset_adjoin K (Set.range g) ⟨j,rfl⟩))
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨j,rfl⟩
      exact IntermediateField.subset_adjoin K (Set.range y) ⟨B.a j,rfl⟩
  constructor
  · change Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = _
    rw [rankEq,independentDegree ig,← actionRank hs A reg,ArticleI.classRank]
    change (Fintype.card J : Cardinal) = (Module.finrank K
      (Submodule.span K (Set.range (rational.mkQ ∘ f))) : Cardinal)
    rw [← B.span_eq,finrank_span_eq_card B.independent]
  · change RingHom.ker (aeval y).toRingHom = _
    rw [hIdeal]
    congr 1
    apply Set.ext
    intro P
    have cmp (c : I → K) : (∀ j, ∑ i, c i * B.M i j = 0) ↔
        ∀ j, (∑ i, c i • A i j) ∈ polynomialRows S :=
      (Functional.classKernel embed B c).symm.trans (actionCriterion hs A reg c)
    have cross (c : I → K) (h : ∀ j, ∑ i, c i * B.M i j = 0) :
        ∑ i, σ (c i) * y i = σ (∑ i, c i * b i) := by
      simp_rw [affineEq,mul_add,Finset.sum_add_distrib,Finset.mul_sum,map_sum,map_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := J))]
      simp only [← mul_assoc,← map_mul,← Finset.sum_mul,← map_sum,h,map_zero,zero_mul,Finset.sum_const_zero,add_zero]
    have expr (c : I → K) :
        (∑ i, C (algebraMap K K (c i)) * (X i - C (b i))) = ArticleI.affine c (∑ i, c i * b i) := by
      simp only [ArticleI.affine,Algebra.algebraMap_self_apply,mul_sub,Finset.sum_sub_distrib,map_sum,map_mul]
    constructor
    · rintro ⟨c,h,rfl⟩
      exact ⟨c,(cmp c).mp h,_,(cross c h).symm,expr c⟩
    · rintro ⟨c,h,k,hk,rfl⟩
      have hh := (cmp c).mpr h
      have eq := σ.injective (hk.trans (cross c hh))
      exact ⟨c,hh,eq.symm ▸ (expr c).symm⟩

end I4Base.Operators

namespace I4Base.Operators
open ArticleI ArticleI.Manuscript I4Descenso NumberField MvPolynomial
open scoped Classical

variable {K₀ : Type} [Field K₀] [NumberField K₀]

/-- At each place the extension is fixed before the choice of a single place
which works for all finite alphabets and lists. -/
theorem onePlace [ExternalInput.Evertse] (r : PlaceRealization K₀) (j : K₀ →+* K) (α : K₀) (nz : α ≠ 0)
    (v₀ : InfinitePlace K₀) (initial : v₀ α < 1)
    (σ : (v : Place K₀) → K →+* evaluationField v)
    (restrict : ∀ v, (σ v).comp j = (r.inclusion v).comp (completionEmbedding v)) :
    ∃ v : Place K₀, mag v α < 1 ∧
      ∀ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (I : Type) [Fintype I]
        (A : I → L → RowRing S), (∀ i h, RegularOperator S (A i h)) →
          let _ := (σ v).toAlgebra
          let y := fun i => Specialization.value (σ v) (action hs (A i)) (σ v (j α))
          Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (classRank A : Cardinal) ∧
            RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
              Ideal.span (embeddedGenerators (σ v) A y) := by
  obtain ⟨v,lt,ind⟩ := commonPlace r j α nz v₀ initial σ restrict auxiliarySupply
  refine ⟨v,lt,?_⟩
  intro S hs L I inst A reg
  exact rankAtEmbedding (σ v) hs A reg (j α) ((norm_evaluationPoint r (restrict v) α).trans_lt lt) ind

theorem onePlaceAt [ExternalInput.Evertse] (a : K) (ha : InDisc a) (r : PlaceRealization (pointField a))
    (σ : (v : Place (pointField a)) → K →+* evaluationField v)
    (restrict : ∀ v, (σ v).comp (pointInclusion a) =
      (r.inclusion v).comp (completionEmbedding v)) :
    ∃ v : Place (pointField a), mag v (pointGenerator a) < 1 ∧
      ∀ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (I : Type) [Fintype I]
        (A : I → L → RowRing S), (∀ i h, RegularOperator S (A i h)) →
          let _ := (σ v).toAlgebra
          let y := fun i => Specialization.value (σ v) (action hs (A i)) (σ v a)
          Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (classRank A : Cardinal) ∧
            RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] evaluationField v).toRingHom =
              Ideal.span (embeddedGenerators (σ v) A y) :=
  onePlace r (pointInclusion a) (pointGenerator a) (fun z => ha.1 (congrArg Subtype.val z))
    (InfinitePlace.mk (embed.comp (pointInclusion a))) ha.2 σ restrict

end I4Base.Operators
