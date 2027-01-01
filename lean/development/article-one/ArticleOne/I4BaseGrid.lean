import ArticleOne.I4BaseBoundary
noncomputable section
namespace I4Base
open ArticleI Finset
open scoped Classical
variable {S : Alphabet}
abbrev Grid (N : S → ℕ) := {a : S →₀ ℕ // ∀ p, a p < N p}

def gridEquiv (N : S → ℕ) : Grid N ≃ (∀ p, Fin (N p)) where
  toFun a p := ⟨a.val p,a.property p⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm (fun p => (x p).val),by simp⟩
  left_inv a := by apply Subtype.ext; ext; simp
  right_inv x := by ext; simp

instance (N : S → ℕ) : Fintype (Grid N) := Fintype.ofEquiv _ (gridEquiv N).symm

def Outer {N : S → ℕ} (a : Grid N) := ∃ p, a.val p + 1 = N p

theorem gridCard (N : S → ℕ) : Fintype.card (Grid N) = ∏ p, N p := by
  rw [Fintype.card_congr (gridEquiv N),Fintype.card_pi]
  simp

theorem inner {N : S → ℕ} (a : Grid N) (h : ¬ Outer a) (p : S) : a.val p + 1 < N p := by
  have t := a.property p
  have e : a.val p + 1 ≠ N p := fun e => h ⟨p,e⟩
  omega

theorem edgeCard (N : S → ℕ) :
    Fintype.card {a : Grid N // Outer a} = (∏ p, N p) - ∏ p, (N p - 1) := by
  let e : {a : Grid N // ¬ Outer a} ≃ Grid (fun p => N p - 1) :=
    { toFun := fun a => ⟨a.val.val,fun p => by dsimp only; have := inner a.val a.property p; omega⟩
      invFun := fun a => ⟨⟨a.val,fun p => by have t : a.val p < N p - 1 := a.property p; omega⟩,
        by rintro ⟨p,h⟩; have t : a.val p < N p - 1 := a.property p; change a.val p + 1 = N p at h; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have c := Fintype.card_subtype_compl (Outer (N := N))
  have b := Fintype.card_subtype_le (Outer (N := N))
  rw [Fintype.card_congr e,gridCard,gridCard] at c
  rw [gridCard] at b
  omega

def advance {N : S → ℕ} (a : Grid N) (h : ¬ Outer a) (p : S) : Grid N :=
  ⟨a.val + Finsupp.single p 1,by
    intro q
    by_cases e : p = q
    · subst q; simpa using inner a h p
    · simpa [Finsupp.single_apply,e] using a.property q⟩

theorem gridInduction {N : S → ℕ} (P : Grid N → Prop)
    (edge : ∀ a, Outer a → P a)
    (step : ∀ a (h : ¬ Outer a), (∀ p, P (advance a h p)) → P a) (a : Grid N) : P a := by
  by_cases h : Outer a
  · exact edge a h
  · apply step a h
    intro p
    exact gridInduction P edge step (advance a h p)
termination_by ∑ p, (N p - a.val p)
decreasing_by
  apply Finset.sum_lt_sum
  · intro q _
    simp [advance]
    omega
  · refine ⟨p,mem_univ _,?_⟩
    have := inner a h p
    simp [advance]
    omega
end I4Base
