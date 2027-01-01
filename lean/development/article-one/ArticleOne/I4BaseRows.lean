import ArticleOne.I4BaseGrid
noncomputable section
namespace I4Base
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {N : S → ℕ}
abbrev Rim (N : S → ℕ) := {a : Grid N // Outer a}

def localRows (w : S → K) (k : Grid N → K) : Ideal (MvPolynomial (Grid N) K) :=
  Ideal.span {P | ∃ (a : Grid N) (h : ¬ Outer a),
    P = X a - (C (k a) + ∑ p, C (w p) * X (advance a h p))}

theorem eliminateGrid (w : S → K) (k : Grid N → K) (y : Grid N → ℂ)
    (rec : ∀ a (h : ¬ Outer a), y a = embed (k a) + ∑ p, embed (w p) * y (advance a h p))
    (ai : AlgebraicIndependent K (y ∘ (Subtype.val : Rim N → Grid N))) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
      (((∏ p, N p) - ∏ p, (N p - 1) : ℕ) : Cardinal) ∧
    RingHom.ker (aeval y : MvPolynomial (Grid N) K →ₐ[K] ℂ).toRingHom = localRows w k := by
  let a := (Subtype.val : Rim N → Grid N)
  let F := IntermediateField.adjoin K (Set.range (y ∘ a))
  have fields : IntermediateField.adjoin K (Set.range y) = F := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      apply gridInduction (fun j => y j ∈ F) _ _ i
      · intro j h
        exact IntermediateField.subset_adjoin K _ ⟨⟨j,h⟩,rfl⟩
      · intro j h ih
        rw [rec j h]
        exact F.add_mem (F.algebraMap_mem _) (F.sum_mem (fun p _ => F.mul_mem (F.algebraMap_mem _) (ih p)))
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact IntermediateField.subset_adjoin K _ ⟨a i,rfl⟩
  constructor
  · rw [fields,← edgeCard N]
    exact independentDegree ai
  apply kernelViaSublist _ y a ai
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,h,rfl⟩
    apply RingHom.mem_ker.mpr
    change aeval y _ = (0 : ℂ)
    simp only [map_sub,map_add,map_sum,map_mul,aeval_X,aeval_C,sub_eq_zero]
    exact rec j h
  intro i
  apply gridInduction (fun j => ∃ q : MvPolynomial (Rim N) K, X j - rename a q ∈ localRows w k) _ _ i
  · intro j h
    exact ⟨X ⟨j,h⟩,by simp [a]⟩
  · intro j h ih
    choose q hq using ih
    refine ⟨C (k j) + ∑ p, C (w p) * q p,?_⟩
    have r : X j - (C (k j) + ∑ p, C (w p) * X (advance j h p)) ∈ localRows w k :=
      Ideal.subset_span ⟨j,h,rfl⟩
    have l : ∑ p, C (w p) * (X (advance j h p) - rename a (q p)) ∈ localRows w k :=
      (localRows w k).sum_mem (fun p _ => Ideal.mul_mem_left _ _ (hq p))
    have t := (localRows w k).add_mem r l
    simp only [mul_sub,sum_sub_distrib] at t
    simp only [map_add,map_sum,map_mul,rename_C]
    convert t using 1
    ring
end I4Base
