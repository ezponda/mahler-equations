import Core.Places183
import Mathlib.Data.Finset.Sum
namespace II184
open MvPolynomial
theorem reindex {K ι : Type} [Field K] {m : ℕ} (α : K) (U : Fin m → PowerSeries K)
    (Y : ι → PowerSeries K) (P : MvPolynomial (Fin m) K)
    (Q : MvPolynomial (Fin m ⊕ ι) (Polynomial K))
    (sp : map (Polynomial.evalRingHom α) Q = rename Sum.inl P)
    (h : eval₂ (algebraMap (Polynomial K) (PowerSeries K)) (Sum.elim U Y) Q = 0) :
    ∃ n : ℕ, ∃ e : Fin n ↪ ι, ∃ R : MvPolynomial (Fin m ⊕ Fin n) (Polynomial K),
      map (Polynomial.evalRingHom α) R = rename Sum.inl P ∧
      eval₂ (algebraMap (Polynomial K) (PowerSeries K)) (Sum.elim U (Y ∘ e)) R = 0 := by
  classical
  let s := Q.vars.toRight
  let a := (Fintype.equivFin s).symm
  let e : Fin (Fintype.card s) ↪ ι :=
    ⟨fun i => (a i).val, Subtype.val_injective.comp a.injective⟩
  let f : Fin m ⊕ Fin (Fintype.card s) → Fin m ⊕ ι := Sum.map id e
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) <;> simp [f]
  have sub : (Q.vars : Set (Fin m ⊕ ι)) ⊆ Set.range f := by
    rintro (i|i) hi
    · exact ⟨Sum.inl i,rfl⟩
    · let j : s := ⟨i,Finset.mem_toRight.mpr hi⟩
      refine ⟨Sum.inr (a.symm j),?_⟩
      change Sum.inr (a (a.symm j)).val = _
      rw [a.apply_symm_apply]
  obtain ⟨R,eq⟩ := exists_rename_eq_of_vars_subset_range Q f inj sub
  refine ⟨_,e,R,?_,?_⟩
  · apply rename_injective f inj
    rw [← map_rename,eq,sp,rename_rename]
    rfl
  · rw [← eq,eval₂_rename] at h
    have comp : Sum.elim U Y ∘ f = Sum.elim U (Y ∘ e) := by
      funext i
      cases i <;> rfl
    rwa [comp] at h
end II184
