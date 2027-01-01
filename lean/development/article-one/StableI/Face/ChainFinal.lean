import StableI.Face.Chain
import StableI.Face.Evaluation
import ArticleOne.I4ContactoAffineField
import ArticleOne.I4ContactoAffineLoss

/-!
# Upper chain of Theorem 2.8 without the subspace theorem (part 2)

**Generated file. Do not edit.** Produced by `lean/tools/derive_face_chain.py`
from the pinned baseline (commit `f5e36566cd78c1bb2818e6f7aa22e1711920bc04`). Each theorem below is a verbatim
copy of the historical theorem of the same name, with exactly these changes:

* the argument `arith : RationalPadicSubspaceTheorem` is replaced by
  `provider : RayMultiplierSupply`;
* the call of `I4Contacto.Angles.r4RayMultipliers` becomes `provider.apply`;
* `I4Descenso.arithmetic` (the subspace theorem) becomes
  `elementaryRayMultipliers`;
* calls between the copied theorems go to the copies in `StableI.Face`;
* uses of `I4Descenso.Specialization.RankAndIdeal`,
  `I4Contacto.AffineClassBasis.evaluatedRankAndIdeal` and
  `I4Contacto.Extension.complex` go to their verbatim copies in
  `StableI.Face.Evaluation` (see `Evaluation.lean`).

Sources (SHA-256):
* `ArticleOne/I4ContactoFaceDependent.lean` · `faceLocalDependent` · `5b5cd6ef67c4ec62474b6331b845e010f6ab1a3aa59aa006591097ce8c035fef`
* `ArticleOne/I4BaseFaceA1.lean` · `specializes` · `f36734f4e5d0e6c98c06911e47a94a66d74712f49665b828f7453012abb18df5`
-/

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles
  Real Finset NumberField MvPolynomial
open scoped Classical

namespace StableI.Face
noncomputable section

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series} {α : K}

set_option maxHeartbeats 1500000 in
/-- Copy of `I4Contacto.Angles.faceLocalDependent` from `ArticleOne/I4ContactoFaceDependent.lean`. -/
theorem faceLocalDependent {F : Type} [NormedField F] [CompleteSpace F]
    {I ι : Type} [Fintype I] [Fintype ι] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : FaceSupport base p q c loss U (Effective.support a)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η →
    StableI.Face.Evaluation.RankAndIdeal φ f α (values51 φ α f) ∧ ∀ u : ℕ,
    ∃ C₁ C₂ h₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ P : MvPolynomial I ℤ,
      MvPolynomial.map (Int.castRingHom K) P ∉ Ideal.span (generators f α) →
      P.totalDegree ≤ u → h₀ ≤ height51 P →
      exp (-(C₁*height51 P*exp (C₂*(log (log (height51 P)))^exponent))) ≤
        ‖eval₂Hom (Int.castRingHom F) (values51 φ α f) P‖ := by
  obtain ⟨B,⟨A⟩⟩ := chooseAffineBasis hs sol φ lt
  let g : ↥B → Series := fun j => f j.val
  let aB : ∀ j, Effective.Data S (g j) := fun j => a j.val
  have covered : FaceSupport base p q c loss U (Effective.support aB) := by
    rintro t ⟨j,hj⟩
    exact cover t ⟨j.val,hj⟩
  have li : LinearIndependent K (cl ∘ g) := A.independent
  obtain ⟨s,h⟩ := StableI.Face.faceLocalHouse hs (fun j : ↥B => sol j.val) li φ nz lt elementaryRayMultipliers
    base pos hp hq ne pc aB covered
  refine ⟨insert α (s ∪ A.constants),?_⟩
  intro L field contains η kind ext
  have fieldTransfer : (s : Set K) ⊆ L := fun x hx => contains (mem_insert_of_mem (mem_union_left _ hx))
  have fieldAffine : (A.constants : Set K) ⊆ L := fun x hx => contains (mem_insert_of_mem (mem_union_right _ hx))
  have value := hasValues51 hs sol φ lt
  have absolute := absoluteValues51 hs sol φ lt
  have independent := basisIndependentOfHouse φ (values51 φ α g) L (by
    intro u
    obtain ⟨a₁,a₂,h₀,_,_,bound⟩ := h L fieldTransfer η kind ext u
    refine ⟨h₀,fun P r nz deg above house z => ?_⟩
    have e := bound P r nz deg above house
    rw [z,norm_zero] at e
    exact (not_le_of_gt (exp_pos _)) e)
  refine ⟨StableI.Face.Evaluation.evaluatedRankAndIdeal A φ (values51 φ α f) value absolute independent,?_⟩
  intro u
  obtain ⟨C₁,C₂,h₀,p₁,p₂,bound⟩ := h L fieldTransfer η kind ext u
  obtain ⟨D,W,pD,pW,house⟩ := A.integralHouse L fieldAffine u
  let V := max 1 ‖(D:F)‖
  have pV : 1 ≤ V := le_max_left _ _
  obtain ⟨C₁',C₂',h₀',p₁',p₂',hh,finish⟩ := shiftedFaceBound (h₀:=h₀) p₁ p₂ (log_nonneg pW) pV
  refine ⟨C₁',C₂',h₀',p₁',p₂',?_⟩
  intro P out degree large
  let P₀ := MvPolynomial.map (Int.castRingHom K) P
  let Q := C (D:K)*A.substitute P₀
  have nzD : (D:K) ≠ 0 := by exact_mod_cast pD.ne'
  have nzQ : Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr nzD) (A.substitute_ne_zero out)
  have degreeQ : Q.totalDegree ≤ u := by
    have d := totalDegree_mul (C (D:K)) (A.substitute P₀)
    rw [totalDegree_C,zero_add] at d
    exact d.trans ((A.substituteDegree P₀).trans (AffineClassBasis.mappedIntegerDegree P |>.trans degree))
  have houseQ : IntegralHouse L Q (exp (height51 P+log W)) := by
    rw [exp_add,exp_log (by linarith),mul_comm]
    exact house P degree
  have above : h₀ ≤ height51 P+log W := by
    have e : h₀ ≤ height51 P := hh.trans large
    linarith [log_nonneg pW]
  have z := bound Q _ nzQ degreeQ above houseQ
  have ev := A.evaluatedSubstitute φ (values51 φ α f) value absolute P₀
  change eval₂Hom φ (values51 φ α g) (A.substitute P₀) = _ at ev
  change _ ≤ ‖eval₂Hom φ (values51 φ α g) (C (D:K)*A.substitute P₀)‖ at z
  rw [map_mul,eval₂Hom_C,map_natCast,ev,norm_mul] at z
  have eq : eval₂Hom φ (values51 φ α f) P₀ =
      eval₂Hom (Int.castRingHom F) (values51 φ α f) P := by
    rw [show P₀ = MvPolynomial.map (Int.castRingHom K) P from rfl,eval₂Hom_map_hom,
      show φ.comp (Int.castRingHom K) = Int.castRingHom F from Subsingleton.elim _ _]
  rw [eq] at z
  exact finish _ _ large (z.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- Copy of `I4Base.PrintedFace.specializes` from `ArticleOne/I4BaseFaceA1.lean`. -/
theorem specializes {ι : Type} [Fintype ι] (hs : PrimeSet S)
    (sol : ∀ i, SolutionOn S (f i)) (hx : InDisc α)
    (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i))
    {p q U : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {c loss : ℝ} (pc : 0 < c) (a : ∀ i, Effective.Data S (f i))
    (cover : Angles.FaceSupport base p q c loss U (Effective.support a)) :
    Specializes f α := by
  obtain ⟨s,h⟩ := StableI.Face.faceLocalDependent hs sol embed hx.1 hx.2 base pos hp hq ne pc a cover
  obtain ⟨L,inst,contains⟩ := I4Contacto.commonField s
  let _ : NumberField L := inst
  obtain ⟨rank,_⟩ := h L contains 1 (Or.inr rfl) (StableI.Face.Evaluation.complex embed L)
  exact ⟨fun i => converges (sol i),values51 embed α f,hasValues51 hs sol embed hx.2,rank⟩

end
end StableI.Face
