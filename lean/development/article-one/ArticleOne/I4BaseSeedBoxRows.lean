import ArticleOne.I4BaseSeedBox

noncomputable section
namespace I4Base.SeedBox
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {N : S → ℕ} {m : ℕ}

abbrev rimInclusion (i : Rim N × Fin m) : Grid N × Fin m := (i.1.val,i.2)

def jetRows {F : Type} [Field F] (w : Fin m → S → F) (b : Grid N × Fin m → F) :
    Ideal (MvPolynomial (Grid N × Fin m) F) :=
  Ideal.span {P | ∃ (a : Grid N) (d : ¬ Outer a) (j : Fin m),
    P = X (a,j) - (C (b (a,j)) + ∑ p, C (w j p) * X (advance a d p,j))}

theorem eliminateJetRows {F E : Type} [Field F] [Field E] [Algebra F E]
    (w : Fin m → S → F) (b : Grid N × Fin m → F) (y : Grid N × Fin m → E)
    (rec : ∀ a (d : ¬ Outer a) j, y (a,j) =
      algebraMap F E (b (a,j)) + ∑ p, algebraMap F E (w j p) * y (advance a d p,j))
    (ai : AlgebraicIndependent F (y ∘ rimInclusion)) :
    IntermediateField.adjoin F (Set.range y) = IntermediateField.adjoin F (Set.range (y ∘ rimInclusion)) ∧
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range y)) = (boxSize N m : Cardinal) ∧
    RingHom.ker (aeval y : MvPolynomial (Grid N × Fin m) F →ₐ[F] E).toRingHom = jetRows w b := by
  let G := IntermediateField.adjoin F (Set.range (y ∘ rimInclusion))
  have fields : IntermediateField.adjoin F (Set.range y) = G := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨⟨a,j⟩,rfl⟩
      apply gridInduction (fun a => y (a,j) ∈ G) _ _ a
      · intro a d
        exact IntermediateField.subset_adjoin F _ ⟨(⟨a,d⟩,j),rfl⟩
      · intro a d ih
        rw [rec a d]
        exact G.add_mem (G.algebraMap_mem _) (G.sum_mem fun p _ => G.mul_mem (G.algebraMap_mem _) (ih p))
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact IntermediateField.subset_adjoin F _ ⟨rimInclusion i,rfl⟩
  have rank : Algebra.trdeg F (IntermediateField.adjoin F (Set.range y)) = (boxSize N m : Cardinal) := by
    rw [fields,show G = _ from rfl,independentDegree ai,Fintype.card_prod,Fintype.card_fin,edgeCard,boxSize]
  refine ⟨fields,rank,?_⟩
  let T := jetRows w b
  have kills : T ≤ RingHom.ker (aeval y).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,d,j,rfl⟩
    apply RingHom.mem_ker.mpr
    change aeval y _ = 0
    simpa only [map_sub,map_add,map_sum,map_mul,aeval_X,aeval_C,sub_eq_zero] using rec a d j
  have reduce (i : Grid N × Fin m) : ∃ q : MvPolynomial (Rim N × Fin m) F,
      X i - rename rimInclusion q ∈ T := by
    rcases i with ⟨a,j⟩
    apply gridInduction (fun a => ∃ q : MvPolynomial (Rim N × Fin m) F,
      X (a,j) - rename rimInclusion q ∈ T) _ _ a
    · intro a d
      exact ⟨X (⟨a,d⟩,j),by simp [rimInclusion]⟩
    · intro a d ih
      choose q hq using ih
      refine ⟨C (b (a,j)) + ∑ p, C (w j p) * q p,?_⟩
      have row : X (a,j) - (C (b (a,j)) + ∑ p, C (w j p) * X (advance a d p,j)) ∈ T :=
        Ideal.subset_span ⟨a,d,j,rfl⟩
      have subs : ∑ p, C (w j p) * (X (advance a d p,j) - rename rimInclusion (q p)) ∈ T :=
        T.sum_mem fun p _ => Ideal.mul_mem_left T _ (hq p)
      have h := T.add_mem row subs
      simp only [mul_sub,sum_sub_distrib] at h
      simp only [map_add,map_sum,map_mul,rename_C]
      convert h using 1
      ring
  choose q hq using reduce
  let π := Ideal.Quotient.mkₐ F T
  have hπ : π = (π.comp (rename rimInclusion)).comp (aeval q) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X]
    exact Ideal.Quotient.eq.mpr (hq i)
  apply le_antisymm _ kills
  intro P van
  have rel : P - rename rimInclusion (aeval q P) ∈ T :=
    Ideal.Quotient.eq.mp (DFunLike.congr_fun hπ P)
  have he := RingHom.mem_ker.mp (kills rel)
  change aeval y (P - rename rimInclusion (aeval q P)) = 0 at he
  have hv : aeval y P = 0 := RingHom.mem_ker.mp van
  rw [map_sub,hv,aeval_rename,zero_sub,neg_eq_zero] at he
  have z := (algebraicIndependent_iff_injective_aeval.mp ai) (he.trans (map_zero _).symm)
  simpa only [z,map_zero,sub_zero] using rel

end I4Base.SeedBox
