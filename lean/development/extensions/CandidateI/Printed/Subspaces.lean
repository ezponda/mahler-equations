import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lemma 5.7 (`stab`): finite unions of subspaces

Article I, Section 5 (`orders.tex`, lines 632 to 652).

* `unions_stabilize`: a decreasing sequence of finite unions of linear subspaces of a
  finite-dimensional vector space stabilizes.
* `unique_irredundant`: over an infinite field, each finite union has a unique irredundant
  presentation, and its members are the maximal subspaces contained in the union.
-/

set_option autoImplicit false

open scoped Classical

namespace CandidateI.Printed.Unions

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- `U` is a finite union of linear subspaces. -/
def IsUnion (k : Type*) {V : Type*} [Field k] [AddCommGroup V] [Module k V] (U : Set V) : Prop :=
  ∃ F : Finset (Submodule k V), U = ⋃ W ∈ F, (W : Set V)

theorem isUnion_inter {U : Set V} (h : IsUnion k U) (A : Submodule k V) :
    IsUnion k (U ∩ A) := by
  obtain ⟨F, rfl⟩ := h
  refine ⟨F.image fun W => W ⊓ A, ?_⟩
  rw [Finset.set_biUnion_finset_image, Set.iUnion₂_inter]
  rfl

theorem stabilize_aux [FiniteDimensional k V] (d : ℕ) : ∀ (A : Submodule k V) (U : ℕ → Set V),
    Module.finrank k A = d → (∀ n, IsUnion k (U n)) → Antitone U → (∀ n, U n ⊆ A) →
    ∃ N, ∀ n, N ≤ n → U n = U N := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro A U hA hU anti sub
    by_cases full : ∀ n, U n = A
    · exact ⟨0, fun n _ => (full n).trans (full 0).symm⟩
    · push Not at full
      obtain ⟨m, hm⟩ := full
      obtain ⟨F, hF⟩ := hU m
      have part : ∀ W ∈ F, ∃ N, ∀ n, N ≤ n → U n ∩ (W : Set V) = U N ∩ (W : Set V) := by
        intro W hW
        have WU : (W : Set V) ⊆ U m := by
          rw [hF]
          exact Set.subset_biUnion_of_mem (u := fun W : Submodule k V => (W : Set V)) hW
        have lt : W < A := by
          refine lt_of_le_of_ne (fun x hx => sub m (WU hx)) ?_
          rintro rfl
          exact hm (Set.Subset.antisymm (sub m) WU)
        exact ih _ (hA ▸ Submodule.finrank_lt_finrank_of_lt lt) W (fun n => U n ∩ (W : Set V)) rfl
          (fun n => isUnion_inter (hU n) W)
          (fun a b h => Set.inter_subset_inter_left _ (anti h)) fun n => Set.inter_subset_right
      choose! N hN using part
      refine ⟨max m (F.sup N), fun n hn => ?_⟩
      have mn : m ≤ n := (le_max_left _ _).trans hn
      have split (n : ℕ) (h : m ≤ n) : U n = ⋃ W ∈ F, U n ∩ (W : Set V) := by
        rw [← Set.inter_iUnion₂, ← hF]
        exact (Set.inter_eq_left.mpr (anti h)).symm
      rw [split n mn, split _ (le_max_left _ _)]
      refine Set.iUnion₂_congr fun W hW => ?_
      have low : N W ≤ max m (F.sup N) := (Finset.le_sup hW).trans (le_max_right _ _)
      rw [hN W hW n (low.trans hn), hN W hW _ low]

/-- **Lemma 5.7 (`stab`), first sentence**: in a finite-dimensional vector space a decreasing sequence
of finite unions of linear subspaces stabilizes.
Difference: the field need not be infinite. -/
theorem unions_stabilize [FiniteDimensional k V] (U : ℕ → Set V) (hU : ∀ n, IsUnion k (U n))
    (decreasing : Antitone U) : ∃ N, ∀ n, N ≤ n → U n = U N :=
  stabilize_aux _ ⊤ U rfl hU decreasing fun _ _ _ => Submodule.mem_top

/-- A subspace contained in a finite union of subspaces lies in one of them. -/
theorem le_of_subset_union [Infinite k] {W : Submodule k V} {F : Finset (Submodule k V)}
    (h : (W : Set V) ⊆ ⋃ W' ∈ F, (W' : Set V)) : ∃ W' ∈ F, W ≤ W' := by
  by_contra none
  push Not at none
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun W' : F => W'.val.comap W.subtype) fun W' e =>
      none W'.val W'.property (Submodule.comap_subtype_eq_top.mp e)
  obtain ⟨W', hW', mem⟩ := Set.mem_iUnion₂.mp (h x.property)
  exact hx ⟨W', hW'⟩ mem

/-- The members of an irredundant presentation are the maximal subspaces contained in the union. -/
theorem mem_iff_maximal [Infinite k] {U : Set V} {F : Finset (Submodule k V)}
    (hF : U = ⋃ W ∈ F, (W : Set V))
    (irredundant : ∀ W ∈ F, (⋃ W' ∈ F.erase W, (W' : Set V)) ≠ U) (W : Submodule k V) :
    W ∈ F ↔ Maximal (fun W : Submodule k V => (W : Set V) ⊆ U) W := by
  have inside : ∀ W ∈ F, (W : Set V) ⊆ U := fun W hW => by
    rw [hF]
    exact Set.subset_biUnion_of_mem (u := fun W : Submodule k V => (W : Set V)) hW
  constructor
  · intro hW
    refine ⟨inside W hW, fun W' hW' le => ?_⟩
    obtain ⟨T, hT, le'⟩ := le_of_subset_union (hF ▸ hW')
    by_cases e : T = W
    · exact e ▸ le'
    · refine absurd ?_ (irredundant W hW)
      refine Set.Subset.antisymm (Set.iUnion₂_subset fun T hT =>
        inside T (Finset.mem_of_mem_erase hT)) ?_
      conv_lhs => rw [hF]
      refine Set.iUnion₂_subset fun R hR => ?_
      by_cases r : R = W
      · rw [r]
        exact fun x hx => Set.mem_iUnion₂.mpr
          ⟨T, Finset.mem_erase.mpr ⟨e, hT⟩, le' (le hx)⟩
      · exact fun x hx => Set.mem_iUnion₂.mpr ⟨R, Finset.mem_erase.mpr ⟨r, hR⟩, hx⟩
  · intro hW
    obtain ⟨T, hT, le⟩ := le_of_subset_union (hF ▸ hW.prop)
    rwa [le_antisymm le (hW.le_of_ge (inside T hT) le)]

/-- **Lemma 5.7 (`stab`), second sentence**: over an infinite field, every finite union of linear
subspaces has a unique irredundant presentation (no member can be omitted), and its members are the
maximal subspaces contained in the union.
Difference: the space need not have finite dimension. -/
theorem unique_irredundant [Infinite k] {U : Set V} (hU : IsUnion k U) :
    ∃ F : Finset (Submodule k V),
      (U = ⋃ W ∈ F, (W : Set V)) ∧ (∀ W ∈ F, (⋃ W' ∈ F.erase W, (W' : Set V)) ≠ U) ∧
      (∀ W, W ∈ F ↔ Maximal (fun W : Submodule k V => (W : Set V) ⊆ U) W) ∧
      ∀ G : Finset (Submodule k V), (U = ⋃ W ∈ G, (W : Set V)) →
        (∀ W ∈ G, (⋃ W' ∈ G.erase W, (W' : Set V)) ≠ U) → G = F := by
  obtain ⟨H, hH⟩ := hU
  let F := H.filter fun W => Maximal (· ∈ H) W
  have hF : U = ⋃ W ∈ F, (W : Set V) := by
    rw [hH]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun W hW => ?_)
      (Set.biUnion_mono (fun W hW => (Finset.mem_filter.mp hW).1) fun W _ => le_rfl)
    obtain ⟨T, le, hT⟩ := H.exists_le_maximal hW
    exact fun x hx => Set.mem_iUnion₂.mpr ⟨T, Finset.mem_filter.mpr ⟨hT.prop, hT⟩, le hx⟩
  have irr : ∀ W ∈ F, (⋃ W' ∈ F.erase W, (W' : Set V)) ≠ U := by
    intro W hW eq
    have sub : (W : Set V) ⊆ ⋃ W' ∈ F.erase W, (W' : Set V) := by
      rw [eq, hF]
      exact Set.subset_biUnion_of_mem (u := fun W : Submodule k V => (W : Set V)) hW
    obtain ⟨T, hT, le⟩ := le_of_subset_union sub
    obtain ⟨ne, hT⟩ := Finset.mem_erase.mp hT
    exact ne (le_antisymm ((Finset.mem_filter.mp hW).2.le_of_ge
      (Finset.mem_filter.mp hT).1 le) le)
  refine ⟨F, hF, irr, mem_iff_maximal hF irr, fun G hG irrG => ?_⟩
  ext W
  rw [mem_iff_maximal hG irrG, mem_iff_maximal hF irr]

end CandidateI.Printed.Unions
