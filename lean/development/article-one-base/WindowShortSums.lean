import MinimalSumHeight

/-! No external finiteness input is needed for blocks with at most
two labels. The primitive nonzero two-term tuples are the two
signs of the same pair. -/
namespace ArticleI.Manuscript
open scoped Classical
open Finset

theorem primitiveBandFiniteness_short (S : Finset ℕ) (n : ℕ) (short : n ≤ 2) :
    PrimitiveBandFiniteness S (Fin n) := by
  intro θ _ _
  rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl|rfl|rfl
  · apply Set.finite_empty.subset
    intro z h
    obtain ⟨i,_⟩ := h.2.1.1
    exact Fin.elim0 i
  · apply Set.finite_empty.subset
    intro z h
    have eq := h.2.1.2.1
    rw [Fin.sum_univ_one] at eq
    exact (h.1 0 eq).elim
  · let row (s : ℤ) (i : Fin 2) := if i = 0 then s else -s
    have finite : Set.Finite ({row 1,row (-1)} : Set (Fin 2 → ℤ)) :=
      (Set.finite_singleton _).insert _
    apply finite.subset
    intro z h
    have eq := h.2.1.2.1
    rw [Fin.sum_univ_two] at eq
    have symm : z 1 = -z 0 := by omega
    have norm : (z 0).natAbs = 1 := h.2.2.1 _ (by
      intro i
      fin_cases i
      · exact dvd_refl _
      · change (z 0).natAbs ∣ (z 1).natAbs
        rw [symm,Int.natAbs_neg])
    have poss : z 0 = 1 ∨ z 0 = -1 := by omega
    have read : z = row (z 0) := by
      funext i
      fin_cases i
      · simp [row]
      · simp [row,symm]
    rcases poss with a|a
    · exact Set.mem_insert_iff.mpr (Or.inl (read.trans (congrArg row a)))
    · exact Set.mem_insert_iff.mpr (Or.inr (read.trans (congrArg row a)))

end ArticleI.Manuscript
