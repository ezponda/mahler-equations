import ArticleOne.I4ContactoAngleBinWeight
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def Patch (g : ℝ) (F : Set (ℝ × ℝ)) (cost : ℝ) : Prop :=
  ∃ (I J : Type) (_ : Countable I) (_ : Countable J) (P : I → Triangle) (N : J → Triangle),
  (∀ i, 0 < (P i).leg) ∧ (∀ j, 0 < (N j).leg) ∧
  (∀ i, posSet (P i) ⊆ F) ∧ (∀ j, negSet (N j) ⊆ F) ∧
  Pairwise (Function.onFun Disjoint (posSet ∘ P)) ∧ Pairwise (Function.onFun Disjoint (negSet ∘ N)) ∧
  (∀ i j, Disjoint (posSet (P i)) (negSet (N j))) ∧
  (F ≤ᵐ[area] (⋃ i, posSet (P i)) ∪ (⋃ j, negSet (N j))) ∧
  (Summable fun i => (P i).leg^(2-g)) ∧ (Summable fun j => (N j).leg^(2-g)) ∧
  (∑' j, (N j).leg^(2-g)) ≤ cost

theorem patchMono {g q : ℝ} {a b : Set (ℝ × ℝ)} (h : Patch g a q)
    (sub : a ⊆ b) (ae : b ≤ᵐ[area] a) : Patch g b q := by
  obtain ⟨I,J,iI,iJ,P,N,pl,nl,ps,ns,pd,nd,c,v,sp,sn,le⟩ := h
  exact ⟨I,J,iI,iJ,P,N,pl,nl,fun i => (ps i).trans sub,fun j => (ns j).trans sub,pd,nd,c,
    ae.trans v,sp,sn,le⟩

theorem emptyPatch {g : ℝ} {F : Set (ℝ × ℝ)} (h : area F=0) :
    Patch g F 0 := by
  have ae : F ≤ᵐ[area] (∅ : Set (ℝ × ℝ)) := ae_le_set.mpr (by simpa using h)
  refine ⟨Empty,Empty,inferInstance,inferInstance,Empty.elim,Empty.elim,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro h; exact h.elim) | (simp; assumption) | simp

theorem patchUnion {g c d : ℝ} {F G : Set (ℝ × ℝ)} (a : Patch g F c) (b : Patch g G d)
    (dis : Disjoint (_root_.interior F) (_root_.interior G)) : Patch g (F ∪ G) (c+d) := by
  obtain ⟨I,J,iI,iJ,P,N,pl,nl,ps,ns,pd,nd,cross,cv,sp,sn,h⟩ := a
  obtain ⟨K,L,iK,iL,U,V,ul,vl,us,vs,ud,vd,cross',cv',su,sv,k⟩ := b
  let p : I ⊕ K → Triangle := Sum.elim P U
  let n : J ⊕ L → Triangle := Sum.elim N V
  have subP i := interior_maximal (ps i) (isOpenPos (P i))
  have subN i := interior_maximal (ns i) (isOpenNeg (N i))
  have subU i := interior_maximal (us i) (isOpenPos (U i))
  have subV i := interior_maximal (vs i) (isOpenNeg (V i))
  refine ⟨I ⊕ K,J ⊕ L,inferInstance,inferInstance,p,n,?_,?_,?_,?_,?_,?_,?_,?_,
    Summable.sum _ sp su,Summable.sum _ sn sv,?_⟩
  · rintro (i|i)
    · exact pl i
    exact ul i
  · rintro (i|i)
    · exact nl i
    exact vl i
  · rintro (i|i)
    · exact (ps i).trans subset_union_left
    exact (us i).trans subset_union_right
  · rintro (i|i)
    · exact (ns i).trans subset_union_left
    exact (vs i).trans subset_union_right
  · rintro (i|i) (j|j) ne
    · exact pd (fun e => ne (congrArg Sum.inl e))
    · exact dis.mono (subP i) (subU j)
    · exact dis.symm.mono (subU i) (subP j)
    exact ud (fun e => ne (congrArg Sum.inr e))
  · rintro (i|i) (j|j) ne
    · exact nd (fun e => ne (congrArg Sum.inl e))
    · exact dis.mono (subN i) (subV j)
    · exact dis.symm.mono (subV i) (subN j)
    exact vd (fun e => ne (congrArg Sum.inr e))
  · rintro (i|i) (j|j)
    · exact cross i j
    · exact dis.mono (subP i) (subV j)
    · exact dis.symm.mono (subU i) (subN j)
    exact cross' i j
  · filter_upwards [cv,cv'] with z a b h
    rcases h with l|r
    · rcases a l with u|v
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp u
        exact Or.inl (Set.mem_iUnion.mpr ⟨Sum.inl i,hi⟩)
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp v
      exact Or.inr (Set.mem_iUnion.mpr ⟨Sum.inl i,hi⟩)
    rcases b r with u|v
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp u
      exact Or.inl (Set.mem_iUnion.mpr ⟨Sum.inr i,hi⟩)
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp v
    exact Or.inr (Set.mem_iUnion.mpr ⟨Sum.inr i,hi⟩)
  rw [Summable.tsum_sum (f := fun i => (n i).leg^(2-g)) sn sv]
  exact add_le_add h k

theorem patchCostMono {g c d : ℝ} {F : Set (ℝ × ℝ)} (h : Patch g F c) (le : c ≤ d) :
    Patch g F d := by
  obtain ⟨I,J,iI,iJ,P,N,pl,nl,ps,ns,pd,nd,c,v,sp,sn,h⟩ := h
  exact ⟨I,J,iI,iJ,P,N,pl,nl,ps,ns,pd,nd,c,v,sp,sn,h.trans le⟩

theorem patches {ι : Type} (S : Finset ι) (V : ι → Set (ℝ × ℝ)) (c : ι → ℝ)
    (g : ℝ) (patch : ∀ i ∈ S, Patch g (V i) (c i))
    (dis : (S : Set ι).PairwiseDisjoint V) :
    Patch g (⋃ i ∈ S, V i) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (emptyPatch (g:=g) (F:=∅) (by simp))
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi]
    apply patchUnion
    · exact patch i (mem_insert_self _ _)
    · exact ih (fun j hj => patch j (mem_insert_of_mem hj))
        (fun j hj k hk e => dis (mem_insert_of_mem hj) (mem_insert_of_mem hk) e)
    apply Disjoint.mono interior_subset interior_subset
    exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
      dis (mem_insert_self _ _) (mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
