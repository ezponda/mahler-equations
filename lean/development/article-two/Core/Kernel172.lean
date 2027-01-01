import Core.Return171
namespace II172
open Polynomial Finset II131 II171
open scoped Classical
variable {K : Type} [Field K] [IsAlgClosed K] {I J : Type}
theorem kernel (p : ℕ) [Fact p.Prime] [CharP K p]
    (s : Finset I) (t : Finset J) (M : I → J → K[X])
    (a : ∀ i j, AdditiveEval (M i j)) (lt : s.card < t.card) :
    ∃ x : J → K[X], (∀ j, AdditiveEval (x j)) ∧ (∃ j ∈ t, x j ≠ 0) ∧
      ∀ i ∈ s, ∑ j ∈ t, (M i j).comp (x j) = 0 := by
  induction s using Finset.induction_on generalizing M t with
  | empty =>
    obtain ⟨j,h⟩ := card_pos.mp (Nat.zero_lt_of_lt lt)
    exact ⟨fun _ => X,fun _ => .id,⟨j,h,X_ne_zero⟩,by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at lt
    by_cases hz : ∀ j ∈ t, M i j = 0
    · obtain ⟨x,b,n,e⟩ := ih t M a (by omega)
      refine ⟨x,b,n,?_⟩
      intro k hk
      rcases mem_insert.mp hk with rfl|h
      · exact sum_eq_zero fun j hj => by rw [hz j hj,zero_comp]
      · exact e k h
    push Not at hz
    obtain ⟨k,hk,n⟩ := hz
    have choices (j : J) : ∃ U V : K[X], AdditiveEval U ∧ AdditiveEval V ∧
        U ≠ 0 ∧ (M i j).comp U = (M i k).comp V := by
      by_cases z : M i j = 0
      · exact ⟨X,0,.id,.zero,X_ne_zero,by rw [z,comp_X,comp_zero,(a i k).origin,map_zero]⟩
      obtain ⟨U,V,u,v,un,_,e⟩ := right p (a i j) (a i k) z n
      exact ⟨U,V,u,v,un,e⟩
    choose U V u v un E using choices
    let T := t.erase k
    let N (r : I) (j : J) := (M r j).comp (U j) - (M r k).comp (V j)
    obtain ⟨x,b,⟨j,hj,nj⟩,e⟩ := ih T N (fun r j =>
      ((a r j).after (u j)).minus ((a r k).after (v j)))
      (by unfold T; rw [card_erase_of_mem hk];omega)
    let W := ∑ m ∈ T, (V m).comp (x m)
    have w : AdditiveEval W := by
      intro y z
      simp only [W,eval_finsetSum,fun m => ((v m).after (b m)) y z,sum_add_distrib]
    let y (m) := if m = k then 0-W else (U m).comp (x m)
    refine ⟨y,fun m => ?_,⟨j,(mem_erase.mp hj).2,?_⟩,?_⟩
    · unfold y
      split
      · exact AdditiveEval.zero.minus w
      · exact (u m).after (b m)
    · rw [show y j = _ from ite_eq_right (mem_erase.mp hj).1]
      exact poscomp (u j) (b j) (un j) nj
    intro r hr
    have H : ∑ m ∈ T, (N r m).comp (x m) = 0 := by
      rcases mem_insert.mp hr with rfl|h
      · simp [N,E]
      · exact e r h
    have S : (M r k).comp W = ∑ m ∈ T, (M r k).comp ((V m).comp (x m)) := by
      unfold W
      generalize T = t'
      induction t' using Finset.induction_on with
      | empty => simp [comp_zero,(a r k).origin]
      | @insert j s h ih => rw [sum_insert h,sum_insert h,(a r k).rightAdd,ih]
    simp only [N,sub_comp,comp_assoc,sum_sub_distrib] at H
    rw [← add_sum_erase _ _ hk]
    have R : ∑ m ∈ T, (M r m).comp (y m) =
        ∑ m ∈ T, (M r m).comp ((U m).comp (x m)) :=
      sum_congr rfl fun m hm => by simp [y,(mem_erase.mp hm).1]
    rw [R,show y k = 0-W from ite_eq_left rfl,(a r k).rightSub,comp_zero,(a r k).origin,map_zero,S,
      sub_eq_zero.mp H]
    abel
end II172
