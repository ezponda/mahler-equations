import Exact.BoxBudget

/-! Construction of the actual basis and a simultaneous period sample. -/
noncomputable section
namespace ArticleI
open scoped Classical
open Submodule Module
variable {T : Alphabet} {L : Labels} {I : Type} [Fintype I]
variable {s : Axis T} {f : I → Series}

theorem splitSpace (W : Submodule K (I → K)) (proper : W ≠ ⊤) :
    ∃ (a b : ℕ) (y : Fin a → I → K) (x : Fin (b+1) → I → K),
      a < Fintype.card I ∧ (∀ i, y i ∈ W) ∧
      (∀ w : Fin (b+1) → K, (∃ i, w i ≠ 0) → (∑ i, w i • x i) ∉ W) ∧
      span K (Set.range (Sum.elim y x)) = ⊤ ∧ LinearIndependent K (Sum.elim y x) := by
  obtain ⟨U,h⟩ := W.exists_isCompl
  have ne : U ≠ ⊥ := by
    intro e
    have v := h.sup_eq_top
    rw [e,sup_bot_eq] at v
    exact proper v
  have pos : 0 < finrank K U := by
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x,hx⟩,fun e => nx (congrArg Subtype.val e)⟩
  let b := finrank K U - 1
  let Y := finBasis K W
  let X := finBasisOfFinrankEq K U (show finrank K U = b+1 by unfold b;omega)
  let y := W.subtype ∘ Y
  let x := U.subtype ∘ X
  let B := (Y.prod X).map (W.prodEquivOfIsCompl U h)
  have e : (⇑B) = Sum.elim y x := by
    funext j
    cases j <;> simp [B,Basis.prod_apply,coe_prodEquivOfIsCompl',y,x]
  have k := finrank_eq_card_basis B
  rw [finrank_pi,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at k
  refine ⟨_,b,y,x,by omega,fun i => (Y i).property,?_,e ▸ B.span_eq,e ▸ B.linearIndependent⟩
  intro w nw hw
  have m : (∑ i, w i • x i) ∈ U := U.sum_mem fun i _ => U.smul_mem _ (X i).property
  have eq := Submodule.disjoint_def.mp h.disjoint _ hw m
  have li : LinearIndependent K x := X.linearIndependent.map' U.subtype U.ker_subtype
  obtain ⟨i,n⟩ := nw
  exact n (Fintype.linearIndependent_iff.mp li w eq i)

namespace PrimitiveBands
variable (r : PrimitiveBands s L f)

theorem sample {Y X : Type} [Fintype X] {y : Y → I → K} {x : X → I → K}
    (slow : ∀ i, y i ∈ r.slow)
    (fast : ∀ w : X → K, (∃ i, w i ≠ 0) → (∑ i, w i • x i) ∉ r.slow) :
    periodSample s.x.val (Fintype.linearCombination K f ∘ y) (Fintype.linearCombination K f ∘ x) := by
  obtain ⟨H,hit⟩ := r.fastTail
  obtain ⟨J,c,cp,deal⟩ := r.sparseBudget H
  refine ⟨s.B,c,r.base,cp,fun A => ?_⟩
  obtain ⟨G,pay⟩ := r.savings A
  obtain ⟨N,save⟩ := r.slowTail G
  refine ⟨N+G+J+r.cost+H,fun n hn => ?_⟩
  obtain ⟨full,small,room⟩ := deal n (by omega)
  refine ⟨s.v*n,r.budget n G,r.front n ∘ y,r.front n ∘ x,pay n (by omega),
    fun i => r.remainder n _,fun i => r.remainder n _,?_,?_,r.box n J,order L,
    r.budget n J,s.B^(n-(J+r.cost)),r.boxPos n J,r.dividesBox n J,r.blockDivides n J,
    r.budgetLine n J,small,?_,?_⟩
  · refine ⟨_,_,r.boxPos n G,r.dividesBox n G,r.budgetLine n G,fun i => ?_⟩
    exact r.membership n G 0 (y i) (fun j a nz lt => Or.inl
      ((save n (by omega) _ (slow i) j a nz lt).trans (Nat.le_add_right _ _)))
  · refine ⟨_,_,r.boxPos n 0,r.dividesBox n 0,(r.budgetLine n 0).trans full,fun i => ?_⟩
    have ok := r.membership n 0 0 (x i) (fun j a nz lt => by
      left
      rw [Nat.sub_zero]
      have z := r.weightLimits j (x i) a nz
      apply Nat.le_of_mul_le_mul_left _ s.pv
      rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm s.v s.u,Nat.mul_assoc]
      exact z.trans (Nat.add_le_add (Nat.mul_le_mul_left _ lt.le) (Nat.le_mul_of_pos_left _ s.pv)))
    apply Submodule.span_mono _ ok
    rintro u ⟨a,ha,l,h,rfl⟩
    refine ⟨a,ha,l,?_,rfl⟩
    rcases h with z|z
    · left
      cases l with
      | none => exact le_trans z full
      | some _ => exact z
    exact Or.inr z
  · intro i
    apply r.membership
    intro j a nz _
    by_cases h : a s.y ≤ s.u*(n-J)
    · exact Or.inl (h.trans (Nat.le_add_right _ _))
    exact Or.inr (r.near j (x i) nz (lt_of_not_ge h))
  intro w nw
  simp only [Function.comp_apply,r.combinedFront]
  obtain ⟨j,a,nz,ax,bx,by'⟩ := hit n (by omega) _ (fast w nw)
  exact r.largeFront _ _ _ j nz ax (room.trans_le
    (Nat.le_of_dvd (indexPos r.ht a) (s.block a bx by')))

include r in
theorem basis (li : LinearIndependent K (cl ∘ f)) :
    ∃ (a b : ℕ) (y : Fin a → Series) (x : Fin (b+1) → Series),
      a < Fintype.card I ∧ span K (Set.range (Sum.elim y x)) = span K (Set.range f) ∧
      LinearIndependent K (Sum.elim y x) ∧ periodSample s.x.val y x := by
  obtain ⟨a,b,y,x,lt,ys,xf,sp,ind⟩ := splitSpace r.slow r.proper
  let M := Fintype.linearCombination K f
  have k : M.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w e
    exact funext (Fintype.linearIndependent_iff.mp (li.of_comp cl) w e)
  have g : Sum.elim (M ∘ y) (M ∘ x) = M ∘ Sum.elim y x := by
    funext j
    cases j <;> rfl
  refine ⟨a,b,M ∘ y,M ∘ x,lt,?_,by rw [g];exact ind.map' M k,r.sample ys xf⟩
  rw [g,Set.range_comp,← Submodule.map_span,sp,Submodule.map_top]
  exact Fintype.range_linearCombination K f
end PrimitiveBands
end ArticleI
