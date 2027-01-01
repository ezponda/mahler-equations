import Core.Extension166
namespace II166
open MvPolynomial
variable {J Ω : Type} [Field Ω] [Infinite Ω]

private theorem bySize (n : ℕ) {I : Type} [Fintype I] (size : Fintype.card I = n)
    (F : (I × J → Ω) →+ (I × J → Ω)) (g : I → ((J → Ω) →+ (J → Ω))) (rank : I → ℕ)
    (diag : ∀ i x, (∀ a, rank a < rank i → ∀ j, x (a,j)=0) →
      ∀ j, F x (i,j) = g i (fun k => x (i,k)) j)
    (sur : ∀ i, Function.Surjective (g i)) (den : ∀ i, KDense (g i)) : KDense F := by
  classical
  induction n generalizing I with
  | zero =>
    have empty := Fintype.card_eq_zero_iff.mp size
    intro P h
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact h x ⟨1,by decide,Subsingleton.elim _ _⟩
  | succ n ih =>
    have ne := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    obtain ⟨i,_,top⟩ := Finset.exists_max_image Finset.univ rank Finset.univ_nonempty
    let D := {a : I // a ≠ i}
    let join (x : D × J → Ω) (y : J → Ω) (z : I × J) :=
      if h : z.1 = i then y z.2 else x (⟨z.1,h⟩,z.2)
    let p (x : I × J → Ω) (z : D × J) := x (z.1.val,z.2)
    let r (x : I × J → Ω) (j : J) := x (i,j)
    have pin (x y) (a : D) (j : J) : join x y (a.val,j) = x (a,j) := by
      simp [join,a.property]
    have rin (x y) (j : J) : join x y (i,j) = y j := by simp [join]
    have combine (x : I × J → Ω) : join (p x) (r x) = x := by
      funext ⟨a,j⟩
      by_cases h : a = i <;> simp [join,h,p,r]
    have bij : Function.Bijective (Function.uncurry join) := by
      constructor
      · rintro ⟨x,y⟩ ⟨u,v⟩ e
        change join x y = join u v at e
        apply Prod.ext
        · funext ⟨a,j⟩
          exact (pin x y a j).symm.trans ((congrFun e (a.val,j)).trans (pin u v a j))
        · funext j
          exact (rin x y j).symm.trans ((congrFun e (i,j)).trans (rin u v j))
      · exact fun x => ⟨(p x,r x),combine x⟩
    have pol : ∀ z, ∃ P : MvPolynomial ((D × J) ⊕ J) Ω, ∀ x y, join x y z = eval (Sum.elim x y) P := by
      rintro ⟨a,j⟩
      by_cases h : a = i
      · exact ⟨X (Sum.inr j),by simp [join,h]⟩
      · exact ⟨X (Sum.inl (⟨a,h⟩,j)),by simp [join,h]⟩
    have add (x u y v) : join (x+u) (y+v) = join x y + join u v := by
      funext z; simp only [join,Pi.add_apply]; split <;> rfl
    let f : (D × J → Ω) →+ (D × J → Ω) := AddMonoidHom.mk' (fun x => p (F (join x 0))) (by
      intro x u
      rw [show join (x+u) 0 = join x 0 + join u 0 by simpa using add x u 0 0,map_add]
      rfl)
    have base : KDense f := by
      have card : Fintype.card D = n := by
        unfold D
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,size]
        omega
      refine ih card f (fun a => g a.val) (fun a => rank a.val) ?_ (fun a => sur a.val) (fun a => den a.val)
      intro a x h j
      change F (join x 0) (a.val,j) = _
      rw [diag a.val _ ?_ j]
      · simp only [pin]
      · intro b hb k
        have be : b ≠ i := by
          intro e; subst b
          exact (top a.val (Finset.mem_univ _)).not_gt hb
        exact (pin x 0 ⟨b,be⟩ k).trans (h ⟨b,be⟩ hb k)
    have vert (y) : F (join 0 y) = join 0 (g i y) := by
      funext ⟨a,j⟩
      have lower (b) (hb : rank b < rank a) (k) : join 0 y (b,k) = 0 := by
        have be : b ≠ i := by
          intro e; subst b
          exact (top a (Finset.mem_univ _)).not_gt hb
        simp [join,be]
      rw [diag a _ lower j]
      by_cases h : a = i
      · subst a; simp only [rin]
      · simp [join,h]
        exact congrFun (map_zero (g a)) j
    have formula (x y) : F (join x y) = join (f x) (r (F (join x 0)) + g i y) := by
      have split : join x y = join x 0 + join 0 y := by simpa using add x 0 0 y
      rw [split,map_add,vert]
      have h := add (f x) 0 (r (F (join x 0))) (g i y)
      rw [add_zero,show join (f x) (r (F (join x 0))) = F (join x 0) from combine _] at h
      exact h.symm
    refine extension F f (g i) join bij pol ?_ ?_ ?_ (map_zero F) (map_zero _) base (den i)
    · funext z; simp [join]
    · intro x y
      obtain ⟨w,hw⟩ := sur i (y - r (F (join x 0)))
      exact ⟨w,by rw [formula,hw,add_sub_cancel]⟩
    · exact fun x y => ⟨r (F (join x 0)) + g i y,fun b => by rw [formula,map_add,add_assoc]⟩

theorem blocks {I : Type} [Fintype I]
    (F : (I × J → Ω) →+ (I × J → Ω)) (g : I → ((J → Ω) →+ (J → Ω))) (rank : I → ℕ)
    (diag : ∀ i x, (∀ a, rank a < rank i → ∀ j, x (a,j)=0) →
      ∀ j, F x (i,j) = g i (fun k => x (i,k)) j)
    (sur : ∀ i, Function.Surjective (g i)) (den : ∀ i, KDense (g i)) : KDense F :=
  bySize _ rfl F g rank diag sur den

end II166
