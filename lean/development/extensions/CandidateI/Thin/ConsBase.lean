import CandidateI.Thin.FinalStatement
import CandidateI.Thin.InvarianceP

/-!
# Consequences of Theorem `thin`: common lemmas

* `rankAndIdeal_of_partA`: assertion (a) of Theorem `thin` (`PartA`) gives the rank-and-ideal
  statement `RankAndIdeal` used by the corollaries (Theorem 2.1 form, `generators`).
* `trace_sub_of_mul`: if every dilation of the support of a list is `s f` with `s` in the support
  of another list and `f` in a finite set of positive integers, the trace at `p` is contained in
  the trace of the other list (Lemma `thininv`(b), `Fam.limSupport_sub_mul`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base.Operators Finset CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Thin.Cons
noncomputable section

variable {S : Alphabet} {L L' : Labels} {I I' : Type}

/-- **Assertion (a) in the form `RankAndIdeal`.** -/
theorem rankAndIdeal_of_partA (hs : PrimeSet S) [Fintype I] (A : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (A i j)) {F : Type} [NormedField F] (φ : K →+* F) (α : K)
    (y : I → F) (h : PartA φ A α y) :
    I4Descenso.Specialization.RankAndIdeal φ (fun i => action hs (A i)) α y := by
  obtain ⟨rank, ker⟩ := h
  refine ⟨rank.trans (congrArg (Nat.cast (R := Cardinal)) (actionRank hs A reg).symm), ?_⟩
  rw [← idealForms_eq hs A reg α]
  exact ker

/-- The trace is monotone in the limiting support. -/
theorem trace_mono {A : I → L → RowRing S} {A' : I' → L' → RowRing S} (p : ℕ)
    (h : limitingSupport A ⊆ limitingSupport A') : trace A p ⊆ trace A' p :=
  fun _ hx => ⟨h hx.1, hx.2⟩

/-- **Lemma `thininv`(b) for traces.** -/
theorem trace_sub_of_mul (hs : PrimeSet S) {A : I → L → RowRing S} {A' : I' → L' → RowRing S}
    {F : Finset ℕ} (hF0 : ∀ f ∈ F, f ≠ 0)
    (h : ∀ t ∈ listSupport A, ∃ s ∈ listSupport A', ∃ f ∈ F, t = s * f) (p : ℕ) :
    trace A p ⊆ trace A' p := by
  refine trace_mono p ?_
  rw [limitingSupport_eq, limitingSupport_eq]
  exact Fam.limSupport_sub_mul S hs hF0 h

end
end CandidateI.Thin.Cons
