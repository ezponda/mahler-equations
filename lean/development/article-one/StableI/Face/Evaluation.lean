import Exact.Targets
import Exact.Bridge
import ArticleOne.I4DescensoSpecialization
import ArticleOne.I4ContactoAffineBasis
import ArticleOne.I4ContactoAffineIdeal
import ArticleOne.I4ContactoAffineNonvanishing
import ArticleOne.I4ContactoEval
import ArticleOne.I4ContactoHouse

/-!
# Evaluation lemmas for the last step of Theorem 2.8

**Generated file. Do not edit.** Produced by `lean/tools/derive_face_chain.py`
from the pinned baseline (commit `f5e36566cd78c1bb2818e6f7aa22e1711920bc04`). Each declaration below is a
verbatim copy of the historical declaration of the same name, placed in its
original `open` and `variable` context; the only change is that references to
the copied `RankAndIdeal` and `fieldReduction` go to the copies.

Why: the three source modules import, through the generic `I4Descenso` stack,
the library that proves the subspace theorem, although none of these
declarations uses it. With these copies the elementary proof of Theorem 2.8
(`StableI.Face.specializes`) compiles without that library.

Sources (SHA-256):
* `ArticleOne/I4DescensoPlaceRank.lean` · `killsGenerators`, `basisReduction`, `fieldReduction`, `RankAndIdeal` · `389f118562c741c8a5947abb54da05741ece3779eefc3389539e704f184b8508`
* `ArticleOne/I4ContactoAffineRank.lean` · `evaluatedRankAndIdeal` · `c0121f69f95e912f9478bd5119c0c39323ec6b086c440bd23b3df9d6e0e21f9b`
* `ArticleOne/I4ContactoAffinePlace.lean` · `complex` · `fe1148c451731c3ec5a81a1eda119b7424f65a9fff0219551e6466bfb311fdf6`
-/

open scoped Classical

namespace StableI.Face.Evaluation
noncomputable section

section
open I4Descenso I4Descenso.Specialization ArticleI MvPolynomial
variable {ι κ : Type}
variable {E : Type} [NormedField E] [CompleteSpace E]
variable [Fintype ι] [Fintype κ] {f : ι → Series} {α : K} {y : ι → E}

section
variable (σ : ArticleI.K →+* E)

theorem killsGenerators
    (v : ∀ i, HasSum (term σ (f i) (σ α)) (y i))
    (conv : ∀ c : ι → K, Summable (fun n => ‖term σ (∑ i, c i • f i) (σ α) n‖)) :
    let _ := σ.toAlgebra
    Ideal.span (generators f α) ≤ RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] E).toRingHom := by
  let _ := σ.toAlgebra
  apply Ideal.span_le.mpr
  rintro _ ⟨c,k,h,rfl⟩
  apply RingHom.mem_ker.mpr
  change aeval y (ArticleI.affine c k) = (0 : E)
  simp only [ArticleI.affine,map_sub,map_sum,map_mul,aeval_C,aeval_X,sub_eq_zero]
  exact regularSum σ h (linearSum σ v c) (conv c)

theorem basisReduction
    (v : ∀ i, HasSum (term σ (f i) (σ α)) (y i))
    (conv : ∀ c : ι → K, Summable (fun n => ‖term σ (∑ i, c i • f i) (σ α) n‖)) (a : κ → ι)
    (span : Submodule.span K (Set.range ((cl ∘ f) ∘ a)) =
      Submodule.span K (Set.range (cl ∘ f))) (i : ι) :
    ∃ q : MvPolynomial κ K, X i - rename a q ∈ Ideal.span (generators f α) := by
  have mem : cl (f i) ∈ Submodule.span K (Set.range ((cl ∘ f) ∘ a)) := by
    rw [span]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp mem
  have hr : ∑ j, residual i a c j • f j ∈ rational := by
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl _ = 0
    rw [map_sum]
    simp only [map_smul]
    rw [residualSum (fun j => cl (f j)) i a c]
    exact sub_eq_zero.mpr hc.symm
  obtain ⟨k,hk⟩ := regularAt σ hr (linearSum σ v _) (conv _)
  let q : MvPolynomial κ K := (∑ l, C (c l) * X l) + C k
  refine ⟨q,Ideal.subset_span ⟨residual i a c,k,hk,?_⟩⟩
  have he := residualSum (fun j => (X j : MvPolynomial ι K)) i a c
  simp only [Algebra.smul_def,algebraMap_eq] at he
  simp only [ArticleI.affine,he,q,map_add,map_sum,map_mul,rename_C,rename_X]
  ring

theorem fieldReduction
    (v : ∀ i, HasSum (term σ (f i) (σ α)) (y i))
    (conv : ∀ c : ι → K, Summable (fun n => ‖term σ (∑ i, c i • f i) (σ α) n‖)) (a : κ → ι)
    (span : Submodule.span K (Set.range ((cl ∘ f) ∘ a)) =
      Submodule.span K (Set.range (cl ∘ f))) :
    let _ := σ.toAlgebra
    IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range (y ∘ a)) := by
  let _ := σ.toAlgebra
  let F := IntermediateField.adjoin K (Set.range (y ∘ a))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨q,hq⟩ := basisReduction σ v conv a span i
    have e := RingHom.mem_ker.mp (killsGenerators σ v conv hq)
    change aeval y (X i - rename a q) = (0 : E) at e
    rw [map_sub,aeval_X,aeval_rename,sub_eq_zero] at e
    change y i ∈ F
    rw [e]
    let t : κ → F := fun l => ⟨y (a l),IntermediateField.subset_adjoin K _ ⟨l,rfl⟩⟩
    have eq : F.val.comp (aeval t) = (aeval (y ∘ a) : MvPolynomial κ K →ₐ[K] E) := by
      apply algHom_ext
      intro l
      rw [AlgHom.comp_apply,aeval_X,aeval_X]
      rfl
    rw [← eq]
    exact (aeval t q).property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨a j,rfl⟩

end

section

def RankAndIdeal (σ : ArticleI.K →+* E) (f : ι → Series) (α : K) (y : ι → E) : Prop :=
  let _ := σ.toAlgebra
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (classRank f : Cardinal) ∧
  RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] E).toRingHom = Ideal.span (generators f α)

end

end

section
open I4Contacto I4Contacto.AffineClassBasis ArticleI Finset MvPolynomial
variable {F I : Type} [NormedField F] [CompleteSpace F] [Fintype I]

section

theorem evaluatedRankAndIdeal {f : I → Series} {α : K} {B : Finset I}
    (A : AffineClassBasis f α B) (φ : K →+* F) (y : I → F)
    (value : ∀ i, HasSum (I4Descenso.Specialization.term φ (f i) (φ α)) (y i))
    (absolute : ∀ i, Summable (fun n => ‖placeTerm φ (φ α) (f i) n‖))
    (independent : let _ := φ.toAlgebra; AlgebraicIndependent K (fun j : ↥B => y j.val)) :
    StableI.Face.Evaluation.RankAndIdeal φ f α y := by
  let : Algebra K F := φ.toAlgebra
  have span : Submodule.span K (Set.range ((cl ∘ f) ∘ (Subtype.val : ↥B → I))) =
      Submodule.span K (Set.range (cl ∘ f)) := by
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨j.val,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change cl (f i) ∈ _
      rw [← A.class_eq i]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  constructor
  · rw [StableI.Face.Evaluation.fieldReduction φ value (absoluteLinearValue φ absolute) Subtype.val span]
    change Algebra.trdeg K (IntermediateField.adjoin K (Set.range (fun j : ↥B => y j.val))) = _
    rw [independentDegree independent,classRank,← span]
    congr 1
    exact (finrank_span_eq_card A.independent).symm
  · have injective := algebraicIndependent_iff_injective_aeval.mp independent
    have e := A.substitutionKernel φ y value absolute
    rw [← e]
    ext P
    simp only [RingHom.mem_ker,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    change eval₂Hom φ y P = 0 ↔ A.substitute P = 0
    rw [← A.evaluatedSubstitute φ y value absolute]
    change aeval (fun j : ↥B => y j.val) (A.substitute P) = 0 ↔ _
    exact map_eq_zero_iff _ injective

end

end

section
open I4Contacto I4Contacto.Extension ArticleI NumberField

section

def complex (φ : K →+* ℂ) (L : IntermediateField ℚ K) [NumberField L] :
    Extension φ L 1 where
  σ := (φ.comp L.val.toRingHom).toRatAlgHom
  arch _ _ := rfl
  finite h := by norm_num at h
  integers h := by norm_num at h

end

end

end
end StableI.Face.Evaluation
