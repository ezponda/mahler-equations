import ReciprocalExternal

/-! A.2 uses rank addition only at reciprocal integers. The broader
regular-system assertion continues to have its original interface. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

/-- Rank additivity for the selected coordinates at the points
needed by the reciprocal branch. -/
def ReciprocalRayRankAdditivity : Prop := by
  classical
  exact
    ∀ (I : Type) [Fintype I] (q : I → ℕ) (g : I → Series),
      (∀ i, 2 ≤ q i) →
      (∀ (i j : I) (m n : ℕ), 0 < m → 0 < n → q i ^ m = q j ^ n → q i = q j) →
      (∀ r ∈ Set.range q, Nonempty (RegularRaySystem r (fun i : {i // q i = r} => g i))) →
      ∀ (b : ℕ), 2 ≤ b → ∀ z, Values g (1/(b:K)) z →
        letI := (Set.finite_range q).fintype
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z)) =
          ∑ r : Set.range q, Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ (Set.range fun i : {i // q i = r.val} => z i))

theorem pureOfReciprocalRayRankAdditivity (external : ReciprocalRayRankAdditivity) :
    Roots.Pure := by
  classical
  intro T b hb I _ g q sol rat prim block indep _ lin z vals groups
  have systems (r : ℕ) (hr : r ∈ Set.range q) :
      Nonempty (RegularRaySystem r (fun i : {i // q i = r} => g i)) := by
    obtain ⟨j,rfl⟩ := hr
    apply regularRaySystem (g := fun i : {i // q i = q j} => g i) (prim j).1
      (fun i => sol i) (fun i => rat i) (lin.comp Subtype.val Subtype.val_injective)
    intro i
    exact Eq.mp (congrArg (fun base => Roots.Block base (g i.val)) i.property) (block i.val)
  let J := Set.range q
  let f (i : I) : J := ⟨q i, Set.mem_range_self i⟩
  let _ : Fintype J := (Set.finite_range q).fintype
  let fibre (r : J) : {i // f i = r} ≃ {i // q i = r.val} :=
    Equiv.subtypeEquivRight (fun i => Subtype.ext_iff)
  apply independentOfFibreTrdegSum f z (fun r => (groups r.val r.property).comp
    (fibre r) (fibre r).injective)
  have rank := external I q g (fun i => (prim i).1) indep systems b hb z vals
  rw [rank]
  apply Finset.sum_congr rfl
  intro r _
  have eq : Set.range (fun i : {i // q i = r.val} => z i) =
      Set.range (fun i : {i // f i = r} => z i) := by
    ext k
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(fibre r).symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨fibre r i, rfl⟩
  exact congrArg (fun t : Set ℂ => Algebra.trdeg ℚ (IntermediateField.adjoin ℚ t)) eq

/-- The precise A.2 target from the verified arithmetic adapter
and the two ray inputs in the scope used by that target. -/
theorem reciprocalOfPublishedSubspaceAtReciprocals
    (arithmetic : PublishedEffectiveSubspaceTheorem)
    (specialize : Roots.Single)
    (rank : ReciprocalRayRankAdditivity) :
    ArticleI.Reciprocal := by
  apply WindowRawArrays.reciprocalOfLongMinimalSumsAndRaySpecialization _ specialize
    (pureOfReciprocalRayRankAdditivity rank)
  intro S hs n _
  exact primitiveBandFinitenessOfSubspace (rationalPadicSubspaceOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace
      (normalizedOfEffectiveRationalPrimePlaces (overRationalsOfPublishedEffectiveSubspace arithmetic))))
    S hs n

end ArticleI.Manuscript
