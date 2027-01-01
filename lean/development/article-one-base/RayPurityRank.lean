import RayAnalytic
import Exact.Bridge
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! The transcendence-degree formulation of purity applies to the
labelled tuple in A.2, including the test for repetitions across bases. -/
namespace ArticleI.Manuscript
open scoped BigOperators

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem independentOfGeneratedFullRank {I F E : Type} [Fintype I] [Field F] [Field E] [Algebra F E]
    (s : I → E)
    (rank : (Fintype.card I : Cardinal) ≤
      Algebra.trdeg F (IntermediateField.adjoin F (Set.range s))) :
    AlgebraicIndependent F s := by
  let L := IntermediateField.adjoin F (Set.range s)
  let x (i : I) : L := ⟨s i, IntermediateField.subset_adjoin F (Set.range s) (Set.mem_range_self i)⟩
  have image : L.val '' Set.range x = Set.range s := by
    rw [← Set.range_comp]
    rfl
  have top : IntermediateField.adjoin F (Set.range x) = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, image, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have alg' : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range x)) L := by
    rw [top]
    infer_instance
  let _ : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range x)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp alg'
  have rank' : Cardinal.mk I ≤ Algebra.trdeg F L := by
    rw [Cardinal.mk_fintype]
    exact rank
  have basis : IsTranscendenceBasis F x :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F x rank'
  exact basis.1.map' L.val.injective

theorem independentOfFibreTrdegSum {I J : Type} [Fintype I] [Fintype J] (f : I → J)
    (s : I → ℂ) (ind : ∀ j, AlgebraicIndependent ℚ (fun i : {i // f i = j} => s i))
    (rank : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range s)) =
      ∑ j : J, Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range fun i : {i // f i = j} => s i))) :
    AlgebraicIndependent ℚ s := by
  classical
  apply independentOfGeneratedFullRank (F := ℚ) (E := ℂ)
  have sizes (j : J) : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range fun i : {i // f i = j} => s i)) =
      Fintype.card {i // f i = j} := ArticleI.independentDegree (ind j)
  have card : (∑ j, Fintype.card {i // f i = j}) = Fintype.card I := by
    simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  calc
    (Fintype.card I : Cardinal) = (∑ j, (Fintype.card {i // f i = j} : Cardinal)) := by
      rw [← Nat.cast_sum, card]
    _ = ∑ j : J, Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range fun i : {i // f i = j} => s i)) :=
      Finset.sum_congr rfl fun j _ => (sizes j).symm
    _ ≤ _ := rank.symm.le

/-- The selected-coordinate equality of transcendence degrees from
Corollary 3.9 of Adamczewski--Faverjon for the companion systems. -/
def ConstantRayRankAdditivity : Prop := by
  classical
  exact
    ∀ (I : Type) [Fintype I] (q : I → ℕ) (g : I → Series),
      (∀ i, 2 ≤ q i) →
      (∀ (i j : I) (m n : ℕ), 0 < m → 0 < n → q i ^ m = q j ^ n → q i = q j) →
      (∀ r ∈ Set.range q, Nonempty (RegularRaySystem r (fun i : {i // q i = r} => g i))) →
      ∀ (α : K), InDisc α → ∀ z, Values g α z →
        letI := (Set.finite_range q).fintype
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z)) =
          ∑ r : Set.range q, Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ (Set.range fun i : {i // q i = r.val} => z i))

theorem pureOfConstantRayRankAdditivity (external : ConstantRayRankAdditivity) :
    ConstantRayPurity := by
  classical
  intro I _ q g large primitive systems α inside z values separate
  let J := Set.range q
  let f (i : I) : J := ⟨q i, Set.mem_range_self i⟩
  let _ : Fintype J := (Set.finite_range q).fintype
  let fibre (r : J) : {i // f i = r} ≃ {i // q i = r.val} :=
    Equiv.subtypeEquivRight (fun i => Subtype.ext_iff)
  apply independentOfFibreTrdegSum f z (fun r => (separate r.val r.property).comp
    (fibre r) (fibre r).injective)
  have rank := external I q g large primitive systems α inside z values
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

end ArticleI.Manuscript
