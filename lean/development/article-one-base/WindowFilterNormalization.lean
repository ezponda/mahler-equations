import WindowRawLabelsBijection
import WindowRawIsolationInput

/-! The signed coefficient weight carries one constant factor for
the whole filter, including its unused positions. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset

/-- Each position contributes once, irrespective of equality of box
sizes. Only the active positions carry a ratio after extracting the
constant term. The signs in those ratios are retained. -/
theorem windowFilterNormalization {I A : Type} [Fintype I] (positions : Finset A)
    (H e : A → ℕ) (P : A → Polynomial ℤ) (used : I → Finset A)
    (disjoint : (Set.univ : Set I).PairwiseDisjoint used)
    (support : ∀ i, used i ⊆ positions)
    (unused : ∀ a ∈ positions, (∀ i, a ∉ used i) → e a = 0)
    (boxes : ∀ a ∈ positions, 0 < H a) (constants : ∀ a ∈ positions, (P a).coeff 0 ≠ 0) :
    (∏ a ∈ positions, ((P a).coeff (e a) : K)) =
      (combinedWindowFilter positions H P).coeff 0 *
        ∏ i : I, ∏ a ∈ used i, (((P a).coeff (e a) : K)/((P a).coeff 0 : K)) := by
  let c (a : A) : K := (P a).coeff 0
  let v (a : A) : K := (P a).coeff (e a)
  let r (a : A) : K := v a/c a
  let U := (univ : Finset I).biUnion used
  have nz (a) (ha : a ∈ positions) : c a ≠ 0 := by
    change ((P a).coeff 0 : K) ≠ 0
    exact_mod_cast constants a ha
  have fact : ∏ a ∈ positions, v a = (∏ a ∈ positions, c a)*∏ a ∈ positions, r a := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro a ha
    change v a = c a*(v a/c a)
    rw [mul_comm,div_mul_cancel₀ _ (nz a ha)]
  have sub : U ⊆ positions := by
    intro a ha
    obtain ⟨i,_,h⟩ := mem_biUnion.mp ha
    exact support i h
  have inactive (a) (ha : a ∈ positions) (h : a ∉ U) : r a = 1 := by
    have zero := unused a ha (fun i hi => h (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩))
    unfold r v
    rw [zero,show ((P a).coeff 0 : K) = c a from rfl,div_self (nz a ha)]
  have split : (∏ a ∈ positions, r a) = ∏ i : I, ∏ a ∈ used i, r a := by
    rw [← prod_subset sub inactive,prod_biUnion]
    intro i hi j hj ne
    exact disjoint (by simp) (by simp) ne
  change (∏ a ∈ positions, v a) = _*(∏ i : I, ∏ a ∈ used i, r a)
  rw [fact,split,combinedWindowFilter_const positions H P boxes,Int.cast_prod]

end ArticleI.Manuscript
