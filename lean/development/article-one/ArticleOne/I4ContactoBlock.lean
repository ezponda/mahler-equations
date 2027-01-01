import ArticleOne.I4ContactoFamily51
import WindowBlockHeights
import WindowTargetHeight
import WindowOutsideBudget
import EvertseRationalDescent
open ArticleI ArticleI.Manuscript Finset Real Filter
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {ι : Type} [Fintype ι] {S : Alphabet}

def signed (D : ι → ℕ) (v : ι → ℤ) : Option ι → ℤ
  | none => -value D v
  | some i => v i * D i

theorem block (D : ι → ℕ) (v : ι → ℤ) (ne : value D v ≠ 0) :
    ∃ T : Finset (Option ι), none ∈ T ∧ MinimalZeroBlock (signed D v) T ∧
      (∀ i ∈ T, signed D v i ≠ 0) ∧
      ∃ j : ι, some j ∈ T ∧ ∀ i : ι, some i ∈ T →
        (signed D v (some i)).natAbs ≤ (signed D v (some j)).natAbs := by
  let y := signed D v
  have z : ∑ i, y i = 0 := by rw [Fintype.sum_option];simp [y,signed,value]
  obtain ⟨B,h,tot,_⟩ := partitionZeroSum y univ z
  have m : none ∈ B.biUnion id := tot.symm ▸ mem_univ _
  obtain ⟨T,ht,t⟩ := mem_biUnion.mp m
  change none ∈ T at t
  obtain ⟨_,zero,min⟩ := h T ht
  have ex : (univ.filter fun i : ι => some i ∈ T).Nonempty := by
    by_contra no
    have e : T = {none} := by
      ext i
      cases i with
      | none => simp [t]
      | some i => simp [show some i ∉ T from fun g => no ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩]
    rw [e,sum_singleton] at zero
    exact ne (neg_eq_zero.mp zero)
  obtain ⟨j,hj,b⟩ := exists_max_image _ (fun i => (y (some i)).natAbs) ex
  have tj := (mem_filter.mp hj).2
  refine ⟨T,t,h T ht,?_,j,tj,fun i hi => b i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
  intro i hi
  cases i with
  | none => exact neg_ne_zero.mpr ne
  | some i =>
    have ss : {some i} ⊂ T :=
      ⟨singleton_subset_iff.mpr hi,fun sub => by simpa using sub t⟩
    simpa using min _ ss (singleton_nonempty _)
