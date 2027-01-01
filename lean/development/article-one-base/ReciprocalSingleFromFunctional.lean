import RayCompanionClassBasis
import RayAffineValues
import ReciprocalCompanionBasisBound
import RayFiniteNumericalBasis
import RayNumericalIndependenceOfCard

/-! The numerical one-base input of A.2 follows from the functional
constant-matrix criterion and the same reciprocal lifting theorem. -/
namespace ArticleI.Manuscript

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 100000
set_option linter.style.haveILetI false

/-- The functional criterion used on independent selections from the
companion system. It concerns formal series over K, including the
coordinate X, and has no numerical specialization premise. -/
def RayFunctionalConstantSystem : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ (I : Type) [Fintype I] (g : I → Series)
    (sys : RegularRaySystem q g) (U : Type) [Fintype U]
    (pick : U ↪ (Σ j : I, Fin (sys.degree j + 1))),
    let x (j : Σ j : I, Fin (sys.degree j + 1)) := V (q ^ j.2.val) (g j.1)
    LinearIndependent K (cl ∘ x ∘ pick) →
    AlgebraicIndependent K (fun j : Option U => j.elim PowerSeries.X (x ∘ pick))

theorem reciprocalSingleFromFunctional (subspace : RationalPadicSubspaceTheorem)
    (functional : RayFunctionalConstantSystem) : Roots.Single := by
  classical
  intro T b hb q hq _ I _ g sol rat block _ ind z vals
  obtain ⟨sys⟩ := regularRaySystem hq.1 sol rat ind block
  let J := Σ j : I, Fin (sys.degree j + 1)
  let x (j : J) := V (q ^ j.2.val) (g j.1)
  let select : I ↪ J := ⟨fun i => ⟨i,0⟩, fun _ _ h => congrArg Sigma.fst h⟩
  have origin : x ∘ select = g := by
    funext j
    change V (q^0) (g j) = g j
    rw [pow_zero, Vone]
  have sInd : LinearIndependent K (cl ∘ x ∘ select) := by
    change LinearIndependent K (cl ∘ (x ∘ select))
    rwa [origin]
  obtain ⟨U, finiteU, pick, extend, preserves, independentU, repr⟩ := rayCompanionClassBasis x select sInd
  letI : Fintype U := finiteU
  let α : K := 1/(b:K)
  let y (j : J) := rayAnalyticSum (x j) (embed α)
  let v (k : U) := y (pick k)
  have sumX (j : J) : HasSum (term (x j) (embed α)) (y j) :=
    ((sys.absolutelyConvergent j) (embed α) (reciprocalDisc hb).2).of_norm.hasSum
  have belongs (j : J) : y j ∈ IntermediateField.adjoin K (Set.range v) := by
    obtain ⟨c,expr⟩ := repr j
    exact rayAffineValueMemField (x ∘ pick) (x j) α v (y j) (fun k => sumX (pick k)) (sumX j) c expr
  obtain ⟨A,_,aSubset,aInd,alg⟩ := rayFiniteNumericalBasis (Set.range y) (Set.finite_range _) ∅
    (Set.empty_subset _) (algebraicIndependent_empty_type_iff.mpr (FaithfulSMul.algebraMap_injective K ℂ))
  letI : Fintype A := ((Set.finite_range y).subset aSubset).fintype
  let a : A → ℂ := Subtype.val
  have algSelected (j : A) : IsAlgebraic (IntermediateField.adjoin K (Set.range v)) (a j) := by
    obtain ⟨k,eq⟩ := aSubset j.property
    let val : IntermediateField.adjoin K (Set.range v) := ⟨y k, belongs k⟩
    have r := isAlgebraic_algebraMap (A := ℂ) val
    change IsAlgebraic (IntermediateField.adjoin K (Set.range v)) j.val
    rw [← eq]
    exact r
  let base (_ : PUnit) := q
  let source (_ : PUnit) := g
  let system (i : PUnit) : RegularRaySystem (base i) (source i) := sys
  let selected (_ : PUnit) := pick
  have fInd (i : PUnit) : AlgebraicIndependent K (fun j : Option U => j.elim PowerSeries.X (x ∘ selected i)) :=
    functional q hq.1 I g sys U pick independentU
  have aRange : Set.range a = A := by ext k; simp [a]
  have algBlock (j : Σ _ : PUnit, Option J) :
      IsAlgebraic (IntermediateField.adjoin K (Set.range a))
        (rayAnalyticBlockVector (fun _ => x) (rayBlockOrbitPoint base α 0) j) := by
    rw [aRange]
    rcases j with ⟨i,_ | j⟩
    · exact isAlgebraic_one
    · have eq : rayBlockOrbitPoint base α 0 i = embed α := by simp [rayBlockOrbitPoint]
      change IsAlgebraic (IntermediateField.adjoin K A) (rayAnalyticSum (x j) (rayBlockOrbitPoint base α 0 i))
      rw [eq]
      exact alg (y j) (Set.mem_range_self j)
  have rank := reciprocalCompanionBasisBound subspace base (fun _ => hq.1)
    (fun i j ne => (ne (Subsingleton.elim _ _)).elim) source system b hb selected a aInd fInd algBlock
  have card : Fintype.card U ≤ Fintype.card A := by simpa using rank
  have eval := (rayNumericalIndependenceOfCard v a aInd algSelected card).comp extend extend.injective
  have numerical : v ∘ extend = z := by
    funext i
    change rayAnalyticSum ((x ∘ (pick ∘ extend)) i) (embed α) = z i
    rw [preserves, origin]
    exact rayAnalyticSum_eq_value (vals i)
  rw [numerical] at eval
  exact eval.restrictScalars (algebraMap ℚ K).injective

end ArticleI.Manuscript
