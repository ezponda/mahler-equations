import ArticleOne.I4ContactoGrlexContact
import ArticleOne.I4ContactoOrder

open ArticleI MvPolynomial Finset Submodule
open scoped Classical
namespace I4Contacto
noncomputable section

variable {I : Type} [Fintype I] {f : I → Series} {p : ℕ} {S : Alphabet}

/-- Split the span into fixed residuals and a basis of mobile classes,
then apply the two eliminations by signed minors. -/
theorem basisContactByGrlexMinors (hp : p.Prime) (hs : PrimeSet S) (ord : OrderOfContact (S.erase p))
    (fix : FixedContact S p) (hf : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) {r : ℕ} (a : Fin (r+1) → I)
    (big : span K (Set.range ((mobile p ∘ f) ∘ a)) = span K (Set.range (mobile p ∘ f)))
    (ind : LinearIndependent K ((mobile p ∘ f) ∘ a)) : contactList f := by
  let V := span K (Set.range f)
  have vf (i : I) : f i ∈ V := subset_span ⟨i,rfl⟩
  have sm (i : I) : mobile p (f i) ∈ span K (Set.range ((mobile p ∘ f) ∘ a)) := by
    rw [big];exact subset_span ⟨i,rfl⟩
  choose c eq using fun i => (mem_span_range_iff_exists_fun K).mp (sm i)
  let x := f ∘ a
  let y (i : I) := f i - ∑ j, c i j • x j
  have yv (i : I) : y i ∈ V :=
    V.sub_mem (vf i) (V.sum_mem fun j _ => V.smul_mem _ (vf (a j)))
  have yf (i : I) : y i ∈ fixedMod p := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change mobile p (y i) = 0
    rw [show y i = _ from rfl,map_sub,map_sum,sub_eq_zero]
    simpa [x] using (eq i).symm
  obtain ⟨J,b,inj,sp,lin⟩ := exists_linearIndependent' K y
  let : Fintype J := Fintype.ofInjective b inj
  have sub : V ≤ family hs := span_le.mpr (by
    rintro _ ⟨i,rfl⟩;exact (familyIff hs _).mpr (hf i))
  have hy : contactList (y ∘ b) := fix _ _ (fun j => (familyIff hs _).mp (sub (yv (b j))))
    (spanClasses li (fun j => yv (b j)) lin) (fun j => yf (b j))
  have h := secondGrlexMinorContact hp hs ord (fun j => yf (b j)) hy (f:=x) (fun j => hf _) ind
  apply contactSpan (LinearIndependent.of_comp cl li) h
  intro i
  let W := span K (Set.range (Sum.elim (y ∘ b) x))
  have low : span K (Set.range (y ∘ b)) ≤ W := span_le.mpr (by
    rintro _ ⟨j,rfl⟩;exact subset_span ⟨Sum.inl j,rfl⟩)
  rw [sp] at low
  have e : y i ∈ W := low (subset_span ⟨i,rfl⟩)
  have t : (∑ j, c i j • x j) ∈ W := W.sum_mem fun j _ =>
    W.smul_mem _ (subset_span ⟨Sum.inr j,rfl⟩)
  change f i ∈ W
  simpa only [y,sub_add_cancel] using W.add_mem e t

theorem orderStepByGrlexMinors (hp : p.Prime) (hs : PrimeSet S) (ord : OrderOfContact (S.erase p))
    (fix : FixedContact S p) : OrderOfContact S := by
  intro ι _ f hf li
  have e : formalInputs f (fun _ => 0) = assign PowerSeries.X f := by
    funext j;cases j <;> simp [formalInputs,assign]
  rw [e]
  obtain ⟨J,a,inj,sp,lin⟩ := exists_linearIndependent' K (mobile p ∘ f)
  let : Fintype J := Fintype.ofInjective a inj
  cases h : Fintype.card J with
  | zero =>
    let : IsEmpty J := Fintype.card_eq_zero_iff.mp h
    apply fix _ _ hf li
    intro i
    apply (Submodule.Quotient.mk_eq_zero _).mp
    have mem : mobile p (f i) ∈ span K (Set.range ((mobile p ∘ f) ∘ a)) := by
      rw [sp];exact subset_span ⟨i,rfl⟩
    obtain ⟨c,e⟩ := (mem_span_range_iff_exists_fun K).mp mem
    rw [Fintype.sum_empty] at e
    exact e.symm
  | succ r =>
    let t := (Fintype.equivFinOfCardEq h).symm
    apply basisContactByGrlexMinors hp hs ord fix hf li (a ∘ t) _ (lin.comp t t.injective)
    rw [← Function.comp_assoc, t.surjective.range_comp]
    exact sp

/-- The order-of-contact theorem with the printed two-step minor descent
in the mobile stage. The fixed stage uses the existing fixed-list estimate. -/
theorem fixedorderByGrlexMinors (hs : PrimeSet S) : OrderOfContact S := by
  induction S using Finset.induction_on with
  | empty => exact emptyAlphabetContact
  | @insert p T h ih =>
    have hp := hs p (mem_insert_self _ _)
    apply orderStepByGrlexMinors hp hs _ (fixedAlphabet hs ⟨p,mem_insert_self _ _⟩)
    rw [erase_insert h]
    exact ih fun j hj => hs j (mem_insert_of_mem hj)

end
end I4Contacto
