import ArticleOne.I4ContactoPivot
open Finset
open scoped Classical
namespace I4Contacto.Effective

theorem retain (S A B : Finset ℤ) (pos : A.Nonempty) (sub : A ⊆ B)
    {K : ℕ} (size : B.card ≤ K*A.card) (C : ℤ → ℤ → Prop)
    (sym : ∀ j k, C j k → C k j)
    (bad : ∀ j k, C j k → ∀ x : ℤ, x-j ∈ A → x-k ∈ B ∧ x-k ∉ A) :
    ∃ E ⊆ S, S.card ≤ K*E.card ∧ ∀ j ∈ E, ∀ k ∈ E, ¬ C j k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases non : S.Nonempty
    · obtain ⟨x,yes,cost⟩ := pivot S A B non pos size
      let U := hit S A x
      let V := hit S B x
      have uv : U ⊆ V := fun j h => mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩
      have vs : V ⊆ S := filter_subset _ _
      have ss : S \ V ⊂ S := by
        obtain ⟨j,hj⟩ := yes
        exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (vs (uv hj)))).2 (uv hj)⟩
      obtain ⟨T,ts,n,ind⟩ := ih _ ss
      have dis : Disjoint U T := disjoint_left.mpr fun _ h k => (mem_sdiff.mp (ts k)).2 (uv h)
      refine ⟨U ∪ T,union_subset (uv.trans vs) (ts.trans sdiff_subset),?_,?_⟩
      · rw [card_union_of_disjoint dis,mul_add]
        have e := card_sdiff_add_card_eq_card vs
        change V.card ≤ K*U.card at cost
        omega
      have cross (j) (hj : j ∈ U) (k) (hk : k ∈ T) (c : C j k) : False :=
        (mem_sdiff.mp (ts hk)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (ts hk)).1,
          (bad j k c x (mem_filter.mp hj).2).1⟩)
      intro j hj k hk c
      rcases mem_union.mp hj with h|h <;> rcases mem_union.mp hk with g|g
      · exact (bad j k c x (mem_filter.mp h).2).2 (mem_filter.mp g).2
      · exact cross j h k g c
      · exact cross k g j h (sym j k c)
      exact ind j h k g c
    · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp non],by simp⟩
