import WindowRawTerm

/-! Local subtotals do not count as extra witnesses. For a fixed
outer label tuple the original Taylor and filter degrees determine
every retained convolution label. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {J π : Type} {g : J → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : J →₀ ℕ} {N : ℕ} {p : Outer e m N}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable {d : CappedOuter e p positions small H P} {n : ℕ}

theorem RetainedTerm.rawLabelsUnique (r t : RetainedTerm d n)
    (rs : r.outer ∈ (positions.disjSum (univ \ d.inside)).finsuppAntidiag n)
    (ts : t.outer ∈ (positions.disjSum (univ \ d.inside)).finsuppAntidiag n)
    (seeds : ∀ i, r.seedDegree i = t.seedDegree i)
    (shifts : ∀ a, r.shiftDegree a = t.shiftDegree a) :
    r.outer = t.outer ∧ r.localDegrees = t.localDegrees := by
  have localEq (a : positions) : r.localDegrees a = t.localDegrees a := by
    ext k
    cases k with
    | none => exact shifts a
    | some i =>
      by_cases hi : d.cover i = a.val
      · have box : (⟨d.cover i,(d.valid i).1⟩ : positions) = a := Subtype.ext hi
        have pair := seeds i.val
        rw [r.seedDegreeInside i,t.seedDegreeInside i,box] at pair
        exact pair
      · have no : some i ∉ d.fibreLabels a.val := by simp [CappedOuter.fibreLabels,hi]
        have z (u : RetainedTerm d n) : u.localDegrees a (some i) = 0 :=
          Finsupp.notMem_support_iff.mp
            (fun h => no ((mem_finsuppAntidiag.mp (u.localDegree a)).2 h))
        rw [z r,z t]
  refine ⟨?_,funext localEq⟩
  ext k
  have outside (k : π ⊕ copies m) (hk : k ∉ positions.disjSum (univ \ d.inside)) :
      r.outer k = t.outer k := by
    rw [Finsupp.notMem_support_iff.mp (fun h => hk ((mem_finsuppAntidiag.mp rs).2 h)),
      Finsupp.notMem_support_iff.mp (fun h => hk ((mem_finsuppAntidiag.mp ts).2 h))]
  cases k with
  | inl a =>
    by_cases ha : a ∈ positions
    · have rsum := (mem_finsuppAntidiag.mp (r.localDegree ⟨a,ha⟩)).1
      have tsum := (mem_finsuppAntidiag.mp (t.localDegree ⟨a,ha⟩)).1
      rw [localEq] at rsum
      exact rsum.symm.trans tsum
    · exact outside (.inl a) (by simp [ha])
  | inr i =>
    by_cases hi : i ∈ d.inside
    · exact outside (.inr i) (by simp [hi])
    · simpa only [RetainedTerm.seedDegree,dif_neg hi] using seeds i

end ArticleI.Manuscript.WindowRawArrays
