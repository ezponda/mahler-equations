import ReciprocalCompanionPurity
import ReciprocalRankEndpoint

/-! The exact distinct-base input in A.2 follows from the same rational
p-adic Subspace Theorem used by the signed-window construction. -/
namespace ArticleI.Manuscript

set_option autoImplicit false
set_option maxHeartbeats 3700000

theorem reciprocalPureOfSubspace (subspace : RationalPadicSubspaceTheorem) : Roots.Pure := by
  classical
  intro T b hb I _ g q sol rat prim block indep diverse lin z vals groups
  let B := Set.range q
  let r (i : I) : B := ⟨q i,Set.mem_range_self i⟩
  letI : Fintype B := (Set.finite_range q).fintype
  letI : Nonempty B := by
    obtain ⟨i,_,_⟩ := diverse
    exact ⟨r i⟩
  let J (u : B) := {i : I // q i = u.val}
  let f (u : B) (j : J u) := g j.val
  have large (u : B) : 2 ≤ u.val := by
    obtain ⟨i,hi⟩ := u.property
    rw [← hi]
    exact (prim i).1
  have separated (u v : B) (ne : u ≠ v) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      u.val ^ m ≠ v.val ^ n := by
    obtain ⟨i,hi⟩ := u.property
    obtain ⟨j,hj⟩ := v.property
    intro eq
    apply ne
    apply Subtype.ext
    exact hi.symm.trans ((indep i j m n hm hn (by rwa [hi,hj])).trans hj)
  have systems (u : B) : Nonempty (RegularRaySystem u.val (f u)) := by
    apply regularRaySystem (g := f u) (large u) (fun j => sol j.val) (fun j => rat j.val)
      (lin.comp Subtype.val Subtype.val_injective)
    intro i
    exact Eq.mp (congrArg (fun base => Roots.Block base (g i.val)) i.property) (block i.val)
  let sys (u : B) := (systems u).some
  have branch (u : B) : AlgebraicIndependent K (fun j : J u => rayAnalyticSum (f u j) (embed (1/(b:K)))) := by
    have read : (fun j : J u => rayAnalyticSum (f u j) (embed (1/(b:K)))) = (fun j : J u => z j.val) :=
      funext fun j => rayAnalyticSum_eq_value (vals j.val)
    rw [read]
    exact (ArticleI.baseChange _).mp (groups u.val u.property)
  have all := reciprocalCompanionPurity subspace (fun u : B => u.val) large separated f sys b hb branch
  let pick (i : I) : Σ u : B, J u := ⟨r i, ⟨i,rfl⟩⟩
  have injective : Function.Injective pick := by
    intro i j eq
    exact congrArg (fun a : Σ u : B, J u => a.2.val) eq
  have result := (all.comp pick injective).restrictScalars (algebraMap ℚ K).injective
  have read : ((fun j : Σ u : B, J u => rayAnalyticSum (f j.1 j.2) (embed (1/(b:K)))) ∘ pick) = z :=
    funext fun i => rayAnalyticSum_eq_value (vals i)
  rwa [read] at result

theorem reciprocalOfSubspaceAndSingle (arithmetic : RationalPadicSubspaceTheorem)
    (specialize : Roots.Single) : ArticleI.Reciprocal := by
  apply WindowRawArrays.reciprocalOfLongMinimalSumsAndRaySpecialization _ specialize
    (reciprocalPureOfSubspace arithmetic)
  intro S hs n _
  exact primitiveBandFinitenessOfSubspace arithmetic S hs n

theorem reciprocalOfPublishedSubspaceAndSingle (arithmetic : PublishedEffectiveSubspaceTheorem)
    (specialize : Roots.Single) : ArticleI.Reciprocal :=
  reciprocalOfSubspaceAndSingle (rationalPadicSubspaceOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace
      (normalizedOfEffectiveRationalPrimePlaces (overRationalsOfPublishedEffectiveSubspace arithmetic)))) specialize

end ArticleI.Manuscript
