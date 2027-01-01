import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Order.Preorder.Finite

/-! A finite algebraic family has a transcendence basis selected from
its entries, extending any prescribed independent subset. -/
namespace ArticleI.Manuscript

open Algebra Set

set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem rayFiniteNumericalBasis {K E : Type} [Field K] [Field E] [Algebra K E]
    (S : Set E) (finite : S.Finite) (s : Set E) (sub : s ⊆ S)
    (ind : AlgebraicIndependent K ((↑) : s → E)) :
    ∃ B : Set E, s ⊆ B ∧ B ⊆ S ∧ AlgebraicIndependent K ((↑) : B → E) ∧
      ∀ a ∈ S, IsAlgebraic (IntermediateField.adjoin K B) a := by
  classical
  let C := {t : Set E | s ⊆ t ∧ t ⊆ S ∧ AlgebraicIndependent K ((↑) : t → E)}
  have finiteC : C.Finite := finite.powerset.subset fun t ht => ht.2.1
  have nonempty : C.Nonempty := ⟨s, Subset.rfl, sub, ind⟩
  obtain ⟨B,hB⟩ := finiteC.exists_maximal nonempty
  obtain ⟨ss, bs, iB⟩ := hB.prop
  refine ⟨B,ss,bs,iB,?_⟩
  intro a ha
  let F := IntermediateField.adjoin K B
  by_cases inB : a ∈ B
  · let c : F := ⟨a, IntermediateField.subset_adjoin K B inB⟩
    exact isAlgebraic_algebraMap c
  · by_contra notalg
    let R := Algebra.adjoin K B
    let u : R →ₐ[K] F := Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin K B)
    letI : Algebra R F := u.toRingHom.toAlgebra
    haveI : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have transcend : Transcendental R a := by
      intro h
      exact notalg (h.extendScalars (show Function.Injective (algebraMap R F) from
        Subalgebra.inclusion_injective (IntermediateField.algebra_adjoin_le_adjoin K B)))
    have range : Set.range ((↑) : B → E) = B := by ext z; simp
    have new := (iB.option_iff_transcendental a).mpr (by rw [range]; exact transcend)
    have iInsert : AlgebraicIndependent K (fun z : ↑(insert a B) => (z : E)) := by
      let e := (Set.subtypeInsertEquivOption inB)
      have hi := new.comp e e.injective
      convert hi using 1
      funext i
      by_cases eq : i.val = a <;> simp [e, Set.subtypeInsertEquivOption, eq]
    have sI : s ⊆ insert a B := ss.trans (Set.subset_insert _ _)
    have bI : B ⊆ insert a B := Set.subset_insert _ _
    have iS : insert a B ⊆ S := Set.insert_subset ha bs
    have mem : insert a B ∈ C := ⟨sI,iS,iInsert⟩
    exact inB (hB.le_of_ge mem bI (Set.mem_insert _ _))

end ArticleI.Manuscript
