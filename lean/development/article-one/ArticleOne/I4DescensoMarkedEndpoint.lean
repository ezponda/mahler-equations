import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoRationalGrowth
import Exact.Equivalence

namespace I4Descenso
open ArticleI NumberField
noncomputable section

variable {K₀ : Type} [Field K₀] [NumberField K₀]

theorem operatorCommonIfNoFinite [ExternalInput.Evertse] (j : K₀ →+* ArticleI.K) (α : K₀)
    (ne : α ≠ 0) (v₀ : InfinitePlace K₀) (initial : v₀ α < 1)
    (noFinite : ∀ v : FinitePlace K₀, 1 ≤ v α) :
    ∃ (v : InfinitePlace K₀) (σ : ArticleI.K →+* ℂ),
      v α < 1 ∧ σ.comp j = v.embedding ∧
        ∀ (I : Type) [Fintype I], Rotation.IndependenceFor (I := I) operatorSeries σ (σ (j α)) := by
  choose σ restriction using fun v : InfinitePlace K₀ => extendComplexEmbedding j v.embedding
  obtain ⟨v,hv,common⟩ :=
    commonInfinitePlace j α ne v₀ initial noFinite σ restriction auxiliarySupply
  exact ⟨v,σ v,hv,restriction v,common⟩

theorem operatorCommonAtMarked [ExternalInput.Evertse] (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ)
    (ι : ArticleI.K →+* ℂ) (mark : Mark.Condition (ι.comp j) α e) :
    ∃ (v : InfinitePlace K₀) (σ : ArticleI.K →+* ℂ),
      v α < 1 ∧ σ.comp j = v.embedding ∧
        ∀ (I : Type) [Fintype I], Rotation.IndependenceFor (I := I) operatorSeries σ (σ (j α)) := by
  choose σ restriction using fun v : InfinitePlace K₀ => extendComplexEmbedding j v.embedding
  obtain ⟨v,hv,common⟩ := commonMarkedPlace j α e ι mark σ restriction auxiliarySupply
  exact ⟨v,σ v,hv,restriction v,common⟩

theorem markedIndependentAt [ExternalInput.Evertse] (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ)
    (mark : Mark.Condition (ArticleI.embed.comp j) α e) (S : Alphabet) :
    ArticleI.IndependentAt S (j α) := by
  intro I _ f sol li y values
  have same (i : I) : Rotation.evalSeries ArticleI.embed (f i) (ArticleI.embed (j α)) = y i :=
    (values i).tsum_eq
  have h := operatorIndependenceAtMarked j α e ArticleI.embed mark I
    f (fun i => ⟨S,sol i⟩) li
  simp only [same] at h
  exact (Rotation.independentAt_iff ArticleI.embed _).mp h

theorem markedAtPoint [ExternalInput.Evertse] (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ)
    (mark : Mark.Condition (ArticleI.embed.comp j) α e) (S : Alphabet) :
    ArticleI.AtPoint S (j α) :=
  specialize ⟨(map_ne_zero j).mpr mark.ne_zero,mark.inside.2⟩ (markedIndependentAt j α e mark S)

open IntermediateField in
abbrev pointField (a : ArticleI.K) := ℚ⟮a⟯

instance pointNumberField (a : ArticleI.K) : NumberField (pointField a) := by
  let _ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) a)
  exact NumberField.mk

def pointGenerator (a : ArticleI.K) : pointField a :=
  ⟨a,IntermediateField.mem_adjoin_simple_self ℚ a⟩

def pointInclusion (a : ArticleI.K) : pointField a →+* ArticleI.K :=
  (IntermediateField.val (pointField a)).toRingHom

def MarkedPoint (a : ArticleI.K) (e : ℕ) :=
  Mark.Condition (ArticleI.embed.comp (pointInclusion a)) (pointGenerator a) e

theorem markedSpecialization [ExternalInput.Evertse] {a : ArticleI.K} {e : ℕ} (h : MarkedPoint a e) (S : Alphabet) :
    AtPoint S a :=
  markedAtPoint (pointInclusion a) (pointGenerator a) e h S

end
end I4Descenso
