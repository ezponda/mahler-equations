import Exact.SlopeSample

/-! The remaining input is a statement on the growth and polynomial
linear independence of increments. It contains no contact estimate. -/
noncomputable section
namespace ArticleI
open Submodule
variable {p q : ℕ}

def slopeDecomposition (p q : ℕ) :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn {p,q} (f i)) →
    LinearIndependent K (cl ∘ f) → (∀ i, f i ∈ fixedMod p) →
    (∀ i, SolutionOn {p} (f i)) ∨
    ∃ (a r : ℕ) (y : Fin a → Series) (x : Fin (r+1) → Series),
      a < Fintype.card I ∧
      span K (Set.range (Sum.elim y x)) = span K (Set.range f) ∧
      LinearIndependent K (Sum.elim y x) ∧ slopeSample p y x

theorem fixedReduction (hp : p.Prime) (hq : q.Prime) (split : slopeDecomposition p q) :
    FixedContact {p,q} p := by
  have hs : PrimeSet {p,q} := by simp [PrimeSet];aesop
  suffices ∀ n : ℕ, ∀ (I : Type) [Fintype I], Fintype.card I = n →
      ∀ f : I → Series, (∀ i, SolutionOn {p,q} (f i)) →
      LinearIndependent K (cl ∘ f) → (∀ i, f i ∈ fixedMod p) → contactList f from
    fun I _ => this _ I rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I _ card f sol li fix
    rcases split I f sol li fix with single | ⟨a,r,y,x,lt,sp,ind,sample⟩
    · exact singletonFixed hp _ f single li fix
    let z := Sum.elim y x
    have mem (j) : z j ∈ span K (Set.range f) := by
      rw [← sp];exact subset_span ⟨j,rfl⟩
    have sub : span K (Set.range f) ≤ family hs := span_le.mpr
      (by rintro _ ⟨i,rfl⟩;exact (familyIff hs _).mpr (sol i))
    have inv : span K (Set.range f) ≤ fixedMod p := span_le.mpr
      (by rintro _ ⟨i,rfl⟩;exact fix i)
    have ly := spanClasses li mem ind
    have fy (i) : y i ∈ fixedMod p := inv (mem (.inl i))
    have fx (i) : x i ∈ fixedMod p := inv (mem (.inr i))
    have sy (i) : SolutionOn {p,q} (y i) := (familyIff hs _).mp (sub (mem (.inl i)))
    have cy := ih a (lt.trans_eq card) (Fin a) (Fintype.card_fin a) y sy
      (ly.comp (Sum.inl : Fin a → Fin a ⊕ Fin (r+1)) Sum.inl_injective) fy
    have all := positiveContact hp fy fx ly (sampleStep sample) cy
    apply contactSpan (LinearIndependent.of_comp cl li) all
    intro i
    rw [sp]
    exact subset_span ⟨i,rfl⟩

theorem orderOfSlopes (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (split : slopeDecomposition p q) : OrderOfContact {p,q} :=
  pairOfFixed hp hq ne (fixedReduction hp hq split)
end ArticleI
