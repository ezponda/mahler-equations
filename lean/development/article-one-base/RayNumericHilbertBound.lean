import RayHilbertExtension
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! A finite algebraic family over the field of a finite independent
family has Hilbert growth bounded by the size of the independent family. -/
namespace ArticleI.Manuscript

open MvPolynomial Module
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option linter.style.haveILetI false

theorem rayNumericHilbertBound {K E T S : Type} [Field K] [Field E] [Algebra K E]
    [Fintype T] [Fintype S] (x : T → E) (ind : AlgebraicIndependent K x) (y : S → E)
    (algebraic : ∀ s, IsAlgebraic (IntermediateField.adjoin K (Set.range x)) (y s)) :
    ∃ C M : ℕ, ∀ n : ℕ,
      Module.finrank K (Submodule.span K {z : E | ∃ w : List S, w.length ≤ n ∧ (w.map y).prod = z}) ≤
        M * (C*n+1)^(Fintype.card T) := by
  classical
  let F₀ := IntermediateField.adjoin K (Set.range x)
  let L := IntermediateField.adjoin F₀ (Set.range y)
  let ρ : L →ₐ[K] E := L.val.restrictScalars K
  let y' (s : S) : L := ⟨y s, IntermediateField.subset_adjoin F₀ _ (Set.mem_range_self s)⟩
  let x₀ (t : T) : F₀ := ⟨x t, IntermediateField.subset_adjoin K _ (Set.mem_range_self t)⟩
  let x' (t : T) : L := algebraMap F₀ L (x₀ t)
  have finite : FiniteDimensional F₀ L := IntermediateField.finiteDimensional_adjoin
    (fun z hz => by obtain ⟨s,rfl⟩ := hz; exact (algebraic s).isIntegral)
  let F := FractionRing (MvPolynomial T K)
  let eq : F ≃ₐ[K] F₀ := ind.aevalEquivField
  let k := (algebraMap F₀ L).comp eq.toRingHom
  letI : Algebra F L := k.toAlgebra
  have semilinear (c : F₀) (z : L) : eq.symm c • z = c • z := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change (algebraMap F₀ L (eq (eq.symm c))) * z = _
    rw [eq.apply_symm_apply]
  have lo : LinearIndepOn F₀ (id : L → L) {1} :=
    (linearIndepOn_singleton_iff F₀).mpr one_ne_zero
  let B₀ := Module.Basis.extend lo
  let J := ↥(lo.extend (Set.subset_univ {1}))
  letI : Fintype J := Fintype.ofFinite J
  let j₀ : J := ⟨1, lo.subset_extend _ (Set.mem_singleton 1)⟩
  let B := B₀.mapCoeffs eq.symm.toRingEquiv semilinear
  have first : B j₀ = 1 := (B₀.mapCoeffs_apply _ _ _).trans (Module.Basis.extend_apply_self lo j₀)
  have same (P : MvPolynomial T K) : algebraMap F L (algebraMap (MvPolynomial T K) F P) = aeval x' P := by
    apply Subtype.val_injective
    have read := ind.aevalEquivField_algebraMap_apply_coe P
    change (eq (algebraMap (MvPolynomial T K) F P) : E) = _
    rw [read]
    exact (comp_aeval_apply (f := x') ρ P).symm
  obtain ⟨C, bound⟩ := rayHilbertExtension x' same B j₀ first y'
  refine ⟨C, Fintype.card J, fun n => ?_⟩
  let W := {z : L | ∃ w : List S, w.length ≤ n ∧ (w.map y').prod = z}
  have range : ρ '' W = {z : E | ∃ w : List S, w.length ≤ n ∧ (w.map y).prod = z} := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, length, rfl⟩, rfl⟩
      exact ⟨w, length, by rw [map_list_prod, List.map_map]; rfl⟩
    · rintro ⟨w, length, rfl⟩
      exact ⟨_, ⟨w, length, rfl⟩, by rw [map_list_prod, List.map_map]; rfl⟩
  rw [← range]
  have sp : Submodule.span K (ρ '' W) = (Submodule.span K W).map ρ.toLinearMap := by
    exact (Submodule.map_span ρ.toLinearMap W).symm
  rw [sp]
  let V := Submodule.span K W
  let v := ρ.toLinearMap.comp V.subtype
  have inj := ρ.injective.comp V.subtype_injective
  have vg : v.range = V.map ρ.toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← vg, LinearMap.finrank_range_of_inj inj]
  exact bound n

end ArticleI.Manuscript
