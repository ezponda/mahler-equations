import RayPurityRank
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Independent reference coordinates give a lower bound for the rank
of any tuple over whose field they are all algebraic. -/
namespace ArticleI.Manuscript

set_option autoImplicit false
set_option maxHeartbeats 3100000

theorem rayNumericalIndependenceOfCard {U T : Type} [Fintype U] [Fintype T]
    (y : U → ℂ) (a : T → ℂ) (ind : AlgebraicIndependent K a)
    (alg : ∀ j, IsAlgebraic (IntermediateField.adjoin K (Set.range y)) (a j))
    (card : Fintype.card U ≤ Fintype.card T) : AlgebraicIndependent K y := by
  let E := IntermediateField.adjoin K (Set.range y)
  let L := IntermediateField.adjoin E (Set.range a)
  let read : L →ₐ[K] ℂ := L.val.restrictScalars K
  let a' (j : T) : L := ⟨a j, IntermediateField.subset_adjoin E _ (Set.mem_range_self j)⟩
  have i' : AlgebraicIndependent K a' :=
    (AlgHom.algebraicIndependent_iff read read.injective).mp ind
  haveI : Algebra.IsAlgebraic E L := IntermediateField.isAlgebraic_adjoin (fun x hx => by
    obtain ⟨j,rfl⟩ := hx
    exact (alg j).isIntegral)
  have rankEq : Algebra.trdeg K E = Algebra.trdeg K L := by
    have zero : Algebra.trdeg E L = 0 := (trdeg_eq_zero_iff).mpr inferInstance
    simpa only [zero, add_zero] using trdeg_add_eq K E (A := L)
  apply independentOfGeneratedFullRank (F := K) y
  rw [← Cardinal.mk_fintype, rankEq]
  exact (by simpa only [Cardinal.mk_fintype, Nat.cast_le] using card : Cardinal.mk U ≤ Cardinal.mk T).trans
    i'.cardinalMk_le_trdeg

end ArticleI.Manuscript
