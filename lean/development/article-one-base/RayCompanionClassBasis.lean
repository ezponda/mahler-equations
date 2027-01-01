import RayConstantMatrix
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A selected independent list of companion coordinates can be enlarged
to a basis of the companion span modulo rational series. -/
namespace ArticleI.Manuscript

open Module
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4100000

theorem rayCompanionClassBasis {I J : Type} [Fintype I] [Fintype J] (x : J → Series)
    (select : I ↪ J) (ind : LinearIndependent K (cl ∘ x ∘ select)) :
    ∃ (U : Type) (_ : Fintype U) (pick : U ↪ J) (extend : I ↪ U),
      pick ∘ extend = select ∧ LinearIndependent K (cl ∘ x ∘ pick) ∧
      ∀ j, ∃ c : U → K, x j - ∑ i, c i • x (pick i) ∈ rational := by
  classical
  let W := Submodule.span K (Set.range (cl ∘ x))
  let a (j : J) : W := ⟨cl (x j), Submodule.subset_span (Set.mem_range_self j)⟩
  let b (i : I) := a (select i)
  have bi : LinearIndependent K b := LinearIndependent.of_comp W.subtype ind
  have sub : Set.range b ⊆ Set.range a := fun _ ⟨i,eq⟩ => ⟨select i,eq⟩
  have independent : LinearIndepOn K id (Set.range b) :=
    (linearIndepOn_range_iff bi.injective id).mpr bi
  have spans : ⊤ ≤ Submodule.span K (Set.range a) := by
    apply ((Submodule.map_le_map_iff_of_injective (f := W.subtype) Subtype.val_injective _ _)).mp
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    exact le_rfl
  let B := Basis.extendLe independent sub spans
  let U := ↥(independent.extend sub)
  letI : Fintype U := ((Set.finite_range a).subset (independent.extend_subset sub)).fintype
  let choose (i : U) : J := (Basis.extendLe_subset independent sub spans (Set.mem_range_self i)).choose
  have read (i : U) : a (choose i) = B i :=
    (Basis.extendLe_subset independent sub spans (Set.mem_range_self i)).choose_spec
  have pickInj : Function.Injective choose := fun i j eq =>
    B.injective ((read i).symm.trans ((congrArg a eq).trans (read j)))
  let lift (i : I) : U := ⟨b i, independent.subset_extend sub (Set.mem_range_self i)⟩
  have liftInj : Function.Injective lift := fun i j eq => bi.injective (congrArg Subtype.val eq)
  -- The basis representatives can be chosen to keep the specified labels,
  -- even when different companion coordinates have equal classes.
  let choose' (j : U) := if h : j ∈ Set.range lift then select h.choose else choose j
  have read' (u : U) : a (choose' u) = B u := by
    by_cases h : u ∈ Set.range lift
    · rw [show choose' u = select h.choose from dif_pos h]
      have eq := congrArg Subtype.val h.choose_spec
      exact eq.trans (Basis.extendLe_apply_self independent sub spans u).symm
    · rw [show choose' u = choose u from dif_neg h]
      exact read u
  have chooseInj : Function.Injective choose' := fun i j eq =>
    B.injective ((read' i).symm.trans ((congrArg a eq).trans (read' j)))
  let pick : U ↪ J := ⟨choose',chooseInj⟩
  let extend : I ↪ U := ⟨lift,liftInj⟩
  have agrees : pick ∘ extend = select := by
    funext j
    have existsj := Set.mem_range_self (f := lift) j
    change choose' (lift j) = select j
    rw [show choose' (lift j) = select existsj.choose from dif_pos existsj]
    exact congrArg select (liftInj existsj.choose_spec)
  have family : W.subtype ∘ B = cl ∘ x ∘ pick := funext fun j =>
    congrArg Subtype.val (read' j).symm
  have ib : LinearIndependent K (cl ∘ x ∘ pick) :=
    family ▸ B.linearIndependent.map' W.subtype (by simp)
  refine ⟨U, inferInstance, pick, extend, agrees, ib, fun j => ?_⟩
  let c (i : U) := B.repr (a j) i
  refine ⟨c, ?_⟩
  have eq := congrArg W.subtype (B.sum_repr (a j))
  rw [map_sum] at eq
  simp only [map_smul] at eq
  change ∑ i : U, c i • (W.subtype ∘ B) i = cl (x j) at eq
  rw [family] at eq
  have rel : cl (x j - ∑ i, c i • x (pick i)) = 0 := by
    rw [map_sub, map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr eq.symm
  exact (Submodule.Quotient.mk_eq_zero rational).mp rel

end ArticleI.Manuscript
