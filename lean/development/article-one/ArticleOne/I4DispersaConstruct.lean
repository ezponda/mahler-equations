import ArticleOne.I4DispersaGeometry
noncomputable section
namespace I4Dispersa
open Finset
open scoped Classical
open MvPolynomial
variable {k ι : Type} [Field k] {N M H c U d g b : ℕ}

theorem construct (v : Fin N → ι → k) (S : Finset Label) (hs : S.Nonempty)
    (F : Label → MvPolynomial ι k)
    (hom : ∀ l ∈ S, (F l).IsHomogeneous l.2) (ne : ∀ l ∈ S, F l ≠ 0)
    (fact : ∀ l ∈ S, (l.2.factorial : k) ≠ 0)
    (size : ∀ l ∈ S, (l.2 : Cardinal) ≤ Cardinal.mk k)
    (deg : ∀ l ∈ S, l.1 ≤ H ∧ l.2 ≤ d) (hc : 1 ≤ c) (top : H+d*U ≤ M)
    (gap : ∀ x y : Fin N, v x ≠ 0 → v y ≠ 0 → y.val < x.val → x.val ≤ g*(x.val-y.val))
    (margin : 2*(d+2)*d < b)
    (bands : ∀ r : Multiset ℕ, r.card ≤ d → ∀ L : (ι → k) →ₗ[k] k, L ≠ 0 →
      b * (univ.filter fun n => L (v n) ≠ 0 ∧ Bad H c U r n.val).card ≤
      (d+2) * (univ.filter fun n => L (v n) ≠ 0).card) :
    ∃ P : Pieces v M H c d g, pool v P.D P.S =
      ∑ l ∈ S, aeval (truncG v) (F l) * Polynomial.X^l.1 := by
  have get (l : Label) : ∃ D : Data ι k l, l ∈ S →
      (∃ V, form D.a D.c V ≠ 0) ∧ piece l.1 D.a D.c v =
        aeval (truncG v) (F l) * Polynomial.X^l.1 := by
    by_cases h : l ∈ S
    · obtain ⟨D,nz,e⟩ := realPiece (F l) (hom l h) (ne l h) (fact l h) (size l h) l.1
      exact ⟨D,fun _ => ⟨nz,e v⟩⟩
    · exact ⟨⟨∅,0⟩,fun e => (h e).elim⟩
  choose D hd using get
  have supp (x : Contribution) (hx : x ∈ S.biUnion (block v D)) (i) (hi : i ∈ x.2.toFinset) :
      ∃ n : Fin N, n.val = i ∧ v n ≠ 0 := by
    obtain ⟨l,hl,e⟩ := mem_biUnion.mp hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp e
    exact supported _ _ _ (fact l hl) m hm i (Multiset.mem_toFinset.mp hi)
  refine ⟨⟨S,D,hs,fact,fun l h => (hd l h).1,fun x => Safe H c U x.2,
    fun _ r n => Bad H c U r n.val,d+2,b,?_,?_,?_,?_,?_⟩,?_⟩
  · intro l hl
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (deg l hl).2) margin
  · intro l hl m hm h
    unfold Safe at h
    push Not at h
    obtain ⟨x,hx,bx⟩ := h
    obtain ⟨n,rfl,_⟩ := supported _ _ _ (fact l hl) m hm x hx
    exact ⟨n,hx,bx⟩
  · intro l hl r hr
    apply bands
    obtain ⟨m,hm,del⟩ := mem_biUnion.mp hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp del
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
    have e : (bag y).card = l.2 := by simp [bag]
    exact (Multiset.card_le_card (Multiset.erase_le _ _)).trans (e.le.trans (deg l hl).2)
  · intro x hx ok
    obtain ⟨nd,good,sm⟩ := geometry hc x.2 ok
    obtain ⟨l,hl,mem⟩ := mem_biUnion.mp hx
    have le := deg l hl
    rw [← (key_block v D l x mem).1] at le
    change x.1 ≤ H ∧ x.2.card ≤ d at le
    exact ⟨nd,le.1,(Multiset.toFinset_card_le _).trans le.2,good,
      (Nat.add_le_add le.1 (sm.trans (Nat.mul_le_mul_right U le.2))).trans top⟩
  · intro x hx _ y hy _
    have both (i) (hi : i ∈ x.2.toFinset ∪ y.2.toFinset) :=
      (mem_union.mp hi).elim (supp x hx i) (supp y hy i)
    intro i hi j hj lt
    obtain ⟨a,rfl,ha⟩ := both i hi
    obtain ⟨z,rfl,hz⟩ := both j hj
    exact gap a z ha hz lt
  · exact sum_congr rfl fun l h => (hd l h).2
end I4Dispersa
