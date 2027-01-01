import ArticleOne.I4ContactoSplit
open ArticleI MvPolynomial Finset Real Submodule
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet}

theorem fixedAlphabet (hs : PrimeSet S) (p : S) : FixedContact S p.val := by
  suffices ∀ n : ℕ, ∀ (I : Type) [Fintype I], Fintype.card I = n →
      ∀ f : I → Series, (∀ i, SolutionOn S (f i)) →
      LinearIndependent K (cl ∘ f) → (∀ i, f i ∈ fixedMod p.val) → contactList f from
    fun I _ => this _ I rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I _ card f sol li fix
    obtain ⟨T,L,h,P,A,ht,sec,eq,least⟩ := sectionFamily hs p sol fix
    let x := includePrime h p
    let D := widen h P
    have d : X x ∣ 1-D := by
      have t := map_dvd (widen h) sec
      rw [map_sub,map_one] at t
      simpa only [D,x,widen,rename_X] using t
    have nd := support_nonempty.mp (show D.support.Nonempty from ⟨_,originMem x D d⟩)
    have z := fun i => (sol i).2.1
    by_cases cone : ∀ b ∈ D.support, logWeight ht x (log x.val) b ≤ 0
    · apply axisContact ht x D nd cone f z _ fix li
      intro i
      unfold D
      rw [eq i]
      exact toSeed (expressionSpan ht x.val _)
    obtain ⟨a,r,y,v,lt,sp,ind,sample⟩ := splitSample ht x D A d least f z eq li cone
    let w := Sum.elim y v
    have mem (j) : w j ∈ span K (Set.range f) := by
      rw [← sp];exact subset_span ⟨j,rfl⟩
    have sub : span K (Set.range f) ≤ family hs := span_le.mpr
      (by rintro _ ⟨i,rfl⟩;exact (familyIff hs _).mpr (sol i))
    have inv : span K (Set.range f) ≤ fixedMod p.val := span_le.mpr
      (by rintro _ ⟨i,rfl⟩;exact fix i)
    have ly := spanClasses li mem ind
    have fy (i) : y i ∈ fixedMod p.val := inv (mem (.inl i))
    have fv (i) : v i ∈ fixedMod p.val := inv (mem (.inr i))
    have sy (i) : SolutionOn S (y i) := (familyIff hs _).mp (sub (mem (.inl i)))
    have cy := ih a (lt.trans_eq card) (Fin a) (Fintype.card_fin a) y sy
      (ly.comp (Sum.inl : Fin a → Fin a ⊕ Fin (r+1)) Sum.inl_injective) fy
    have all := positiveContact (hs _ p.property) fy fv ly (sampleStep sample) cy
    apply contactSpan (LinearIndependent.of_comp cl li) all
    intro i
    rw [sp]
    exact subset_span ⟨i,rfl⟩

theorem fixedorder (hs : PrimeSet S) : OrderOfContact S := by
  induction S using Finset.induction_on with
  | empty => exact emptyAlphabetContact
  | @insert p T h ih =>
    have hp := hs p (mem_insert_self _ _)
    apply orderStep hp hs _ (fixedAlphabet hs ⟨p,mem_insert_self _ _⟩)
    rw [erase_insert h]
    exact ih fun j hj => hs j (mem_insert_of_mem hj)
