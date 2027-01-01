import ArticleOne.BRank
noncomputable section
namespace I6B
open ArticleI ArticleI.Manuscript I4Base
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {I : Type} [Fintype I]

theorem periodic_specializes (a : I → Weight S M b D)
    (p : ∀ i, Periodic (a i).seq) {x : K} (hx : InDisc x) :
    Specializes (series a) x := by
  let g := series a
  have conv : ∀ i, Converges (g i) := fun i => (a i).converges
  let y := fun i => ∑' n, term (g i) (embed x) n
  have v : Values g x y := fun i => (conv i _ hx.2).of_norm.hasSum
  refine ⟨conv,y,v,?_⟩
  let u : Empty → I := Empty.elim
  have span : Submodule.span K (Set.range ((cl ∘ g) ∘ u)) =
      Submodule.span K (Set.range (cl ∘ g)) := by
    have Z : ∀ i, (cl ∘ g) i = 0 := fun i =>
      (Submodule.Quotient.mk_eq_zero rational).mpr (periodic_rational (p i))
    apply le_antisymm
    · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [Z]
      exact zero_mem _
  have ai : AlgebraicIndependent K (y ∘ u) := algebraicIndependent_empty_type
  have li : LinearIndependent K ((cl ∘ g) ∘ u) := linearIndependent_empty_type
  constructor
  · rw [fieldReduction v u span,independentDegree ai,classRank,← span,finrank_span_eq_card li]
  · exact kernelViaSublist _ y u ai (killsGenerators v) (basisReduction v u span)
end I6B
