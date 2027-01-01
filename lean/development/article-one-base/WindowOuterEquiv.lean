import WindowAllFibres

/-! Outer operator labels are exactly independent choices at the
original occurrences. The single label at the filter contributes
no multiplicity. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J : Type} {g : J → Series}
variable (e : ∀ j, WindowFactorExpansion (g j))
variable (m : J →₀ ℕ) (N : ℕ)

abbrev OperatorLabels := ∀ i : copies m, (e i.val.1).terms N

theorem chooseTag_mem (p : Outer e m N) (i : copies m) :
    chooseTag e p i ∈ (e i.val.1).terms N :=
  (mem_pi.mp p.property) (.some i.val) (by simp [filterCopies,i.property])

theorem fromSomeMem (i : Σ j : J, Fin (m j)) (hi : some i ∈ filterCopies m) :
    i ∈ copies m := by
  simpa [filterCopies] using hi

def labelsToOuter (a : OperatorLabels e m N) : Outer e m N :=
  let f : ∀ i ∈ filterCopies m, Tag e m i
    | none, _ => ()
    | some i, hi => (a ⟨i,fromSomeMem m i hi⟩).val
  ⟨f, Finset.mem_pi.mpr (by
    intro i hi
    cases i
    · exact Finset.mem_singleton_self ()
    · exact (a ⟨_,fromSomeMem m _ hi⟩).property)⟩

/-- Neither repetitions of the same variable nor equal operator
coefficients identify distinct occurrence labels. -/
def outerEquiv : Outer e m N ≃ OperatorLabels e m N where
  toFun p i := ⟨chooseTag e p i,chooseTag_mem e m N p i⟩
  invFun := labelsToOuter e m N
  left_inv p := by
    apply Subtype.ext
    funext i hi
    cases i
    · change () = (_ : Unit)
      exact Subsingleton.elim _ _
    · rfl
  right_inv a := by
    funext i
    rfl

theorem chooseTag_labelsToOuter (a : OperatorLabels e m N) (i : copies m) :
    chooseTag e (labelsToOuter e m N a) i = (a i).val := rfl

end ArticleI.Manuscript.WindowRawArrays
