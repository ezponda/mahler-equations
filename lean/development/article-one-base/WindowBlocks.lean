import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Partition of a labelled coefficient equality into minimal zero sums. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

/-- Labels preserve multiplicities, even when two summands have equal values. -/
def MinimalZeroBlock {ι G : Type} [AddCommMonoid G] (y : ι → G) (T : Finset ι) : Prop :=
  T.Nonempty ∧ (∑ i ∈ T, y i) = 0 ∧
    ∀ U ⊂ T, U.Nonempty → (∑ i ∈ U, y i) ≠ 0

/-- Every finite labelled zero sum splits into disjoint nonempty minimal
zero blocks. This includes the empty sum, whose partition is empty. -/
theorem partitionZeroSum {ι G : Type} [DecidableEq ι] [AddCommGroup G]
    (y : ι → G) (S : Finset ι) (zero : (∑ i ∈ S, y i) = 0) :
    ∃ B : Finset (Finset ι),
      (∀ T ∈ B, MinimalZeroBlock y T) ∧ B.biUnion id = S ∧
      (B : Set (Finset ι)).PairwiseDisjoint id := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · subst S
      exact ⟨∅,by simp⟩
    by_cases minimal : MinimalZeroBlock y S
    · exact ⟨{S},by simpa using minimal⟩
    have nonempty : S.Nonempty := nonempty_iff_ne_empty.mpr empty
    have ex : ∃ T ⊂ S, T.Nonempty ∧ (∑ i ∈ T, y i) = 0 := by
      by_contra neg
      apply minimal
      exact ⟨nonempty,zero,fun T hT hn hz => neg ⟨T,hT,hn,hz⟩⟩
    obtain ⟨T,ts,tn,tz⟩ := ex
    have cs : S \ T ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
      intro eq
      obtain ⟨i,hi⟩ := tn
      exact (mem_sdiff.mp (eq.symm ▸ (ts.le hi))).2 hi
    have cz : (∑ i ∈ S \ T, y i) = 0 := by
      have total := sum_sdiff (f := y) ts.le
      simpa [tz,zero] using total
    obtain ⟨BT,mt,ut,dt⟩ := ih T ts tz
    obtain ⟨BC,mc,uc,dc⟩ := ih (S \ T) cs cz
    refine ⟨BT ∪ BC,?_,?_,?_⟩
    · intro U hU
      rcases mem_union.mp hU with h | h
      · exact mt U h
      · exact mc U h
    · rw [union_biUnion,ut,uc,union_sdiff_of_subset ts.le]
    · have cross (U : Finset ι) (hU : U ∈ BT) (V : Finset ι) (hV : V ∈ BC) :
          Disjoint U V := by
        apply disjoint_left.mpr
        intro i hi hv
        have h1 : i ∈ T := ut ▸ (mem_biUnion.mpr ⟨U,hU,hi⟩ : i ∈ BT.biUnion id)
        have h2 : i ∈ S \ T := uc ▸ (mem_biUnion.mpr ⟨V,hV,hv⟩ : i ∈ BC.biUnion id)
        exact (mem_sdiff.mp h2).2 h1
      intro U hU V hV ne
      rcases mem_union.mp hU with hU | hU <;> rcases mem_union.mp hV with hV | hV
      · exact dt hU hV ne
      · exact cross U hU V hV
      · exact (cross V hV U hU).symm
      · exact dc hU hV ne

/-- The matching stage of isolation. Once the arithmetic exclusions show
that a minimal block has at most one target and every target block has at
least one mixed occurrence, the mixed-degree bound gives exactly one. -/
theorem matchTargetBlocks {ι : Type} [DecidableEq ι] (y : ι → ℤ)
    (S W M : Finset ι) (zero : (∑ i ∈ S, y i) = 0)
    (targetSubset : W ⊆ S) (degree : M.card ≤ W.card)
    (oneTarget : ∀ T ⊆ S, MinimalZeroBlock y T → ∀ u ∈ W, ∀ v ∈ W,
      u ∈ T → v ∈ T → u = v)
    (hasMixed : ∀ T ⊆ S, MinimalZeroBlock y T → ∀ u ∈ W, u ∈ T →
      ∃ v ∈ M, v ∈ T) :
    ∃ B : Finset (Finset ι), (∀ T ∈ B, MinimalZeroBlock y T) ∧ B.biUnion id = S ∧
      (B : Set (Finset ι)).PairwiseDisjoint id ∧
      ∃ e : W ≃ M, ∀ u : W, ∃ T ∈ B, u.val ∈ T ∧ (e u).val ∈ T ∧
        ∀ v : M, v.val ∈ T → v = e u := by
  obtain ⟨B,hB,total,disj⟩ := partitionZeroSum y S zero
  have inside (T : Finset ι) (hT : T ∈ B) : T ⊆ S := by
    intro i hi
    rw [← total]
    exact mem_biUnion.mpr ⟨T,hT,hi⟩
  have uniqueBlock {T U : Finset ι} (hT : T ∈ B) (hU : U ∈ B)
      {i : ι} (ht : i ∈ T) (hu : i ∈ U) : T = U := by
    by_contra ne
    exact disjoint_left.mp (disj hT hU ne) ht hu
  have data (u : W) : ∃ T ∈ B, u.val ∈ T ∧ ∃ v : M, v.val ∈ T := by
    have hu := targetSubset u.property
    rw [← total] at hu
    obtain ⟨T,hT,huT⟩ := mem_biUnion.mp hu
    obtain ⟨v,hv,hvT⟩ := hasMixed T (inside T hT) (hB T hT) u u.property huT
    exact ⟨T,hT,huT,⟨v,hv⟩,hvT⟩
  choose T hT huT f hf using data
  have inj : Function.Injective f := by
    intro u v eq
    have same := uniqueBlock (hT u) (hT v) (hf u) (eq.symm ▸ hf v)
    apply Subtype.ext
    apply oneTarget (T u) (inside _ (hT u)) (hB _ (hT u)) u u.property v v.property (huT u)
    exact same.symm ▸ huT v
  have card : Fintype.card W = Fintype.card M :=
    Nat.le_antisymm (Fintype.card_le_of_injective f inj) (by simpa using degree)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩)
  refine ⟨B,hB,total,disj,e,fun u => ⟨T u,hT u,huT u,hf u,?_⟩⟩
  intro v hv
  obtain ⟨u',eq⟩ := e.surjective v
  change f u' = v at eq
  have same := uniqueBlock (hT u) (hT u') hv (eq ▸ hf u')
  have uw : u = u' := by
    apply Subtype.ext
    exact oneTarget (T u) (inside _ (hT u)) (hB _ (hT u))
      u u.property u' u'.property (huT u) (same.symm ▸ huT u')
  exact eq.symm.trans (congrArg f uw.symm)

end ArticleI.Manuscript
