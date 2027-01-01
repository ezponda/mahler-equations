import ReciprocalCompanionBasisBound
import RaySpecializationDescent
import RayFiniteNumericalBasis
import RayNumericalIndependenceOfCard

/-! Purity at a reciprocal integer for the actual companion systems,
including a restriction to their originally selected coordinates. -/
namespace ArticleI.Manuscript

set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option linter.style.haveILetI false

theorem reciprocalCompanionPurity (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i^m ≠ q j^n)
    (f : ∀ i, J i → Series) (sys : ∀ i, RegularRaySystem (q i) (f i))
    (b : ℕ) (hb : 2 ≤ b) :
    let α : K := 1/(b:K)
    (∀ i, AlgebraicIndependent K (fun j => rayAnalyticSum (f i j) (embed α))) →
    AlgebraicIndependent K (fun j : Σ i, J i => rayAnalyticSum (f j.1 j.2) (embed α)) := by
  classical
  dsimp only
  intro ind
  let α : K := 1/(b:K)
  let L (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
  let x (i : I) (j : L i) := V (q i ^ j.2.val) (f i j.1)
  let ξ := rayBlockOrbitPoint q α 0
  let y (i : I) (j : L i) := rayAnalyticSum (x i j) (ξ i)
  let o (i : I) (j : J i) := rayAnalyticSum (f i j) (embed α)
  have origin (i : I) : ξ i = embed α := by simp [ξ, rayBlockOrbitPoint]
  have first (i : I) (j : J i) : y i ⟨j,0⟩ = o i j := by
    change rayAnalyticSum (V (q i ^ (0 : Fin ((sys i).degree j+1)).val) (f i j)) (ξ i) = _
    simp [Vone, origin, o]
  have block (i : I) : ∃ B : Set ℂ, Set.range (o i) ⊆ B ∧ B ⊆ Set.range (y i) ∧
      AlgebraicIndependent K ((↑) : B → ℂ) ∧
      ∀ a ∈ Set.range (y i), IsAlgebraic (IntermediateField.adjoin K B) a := by
    apply rayFiniteNumericalBasis _ (Set.finite_range _) _ _ (ind i).to_subtype_range
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j,0⟩, first i j⟩
  choose B contains small basis algBlock using block
  letI (i : I) : Fintype (B i) := ((Set.finite_range (y i)).subset (small i)).fintype
  have read (i : I) (a : B i) : ∃ j : L i, y i j = a.val := small i a.property
  choose index idx using read
  let p (i : I) : B i ↪ L i := ⟨index i, fun a c eq => by
    apply Subtype.ext
    exact (idx i a).symm.trans ((congrArg (y i) eq).trans (idx i c))⟩
  let v (j : Σ i, B i) : ℂ := j.2.val
  have fInd (i : I) : AlgebraicIndependent K (fun j : Option (B i) => j.elim PowerSeries.X (x i ∘ p i)) := by
    apply raySpecializationDescent (x i ∘ p i) (fun j => (sys i).absolutelyConvergent _) α (reciprocalDisc hb)
    have exactVals : (fun j : B i => rayAnalyticSum ((x i ∘ p i) j) (embed α)) = ((↑) : B i → ℂ) := by
      funext a
      rw [← origin i]
      exact idx i a
    rw [exactVals]
    exact basis i
  let full (j : Σ i, L i) := y j.1 j.2
  obtain ⟨T,_,tSub,tBasis,algT⟩ := rayFiniteNumericalBasis (Set.range full) (Set.finite_range _) ∅
    (Set.empty_subset _) (algebraicIndependent_empty_type_iff.mpr (FaithfulSMul.algebraMap_injective K ℂ))
  letI : Fintype T := ((Set.finite_range full).subset tSub).fintype
  let a : T → ℂ := Subtype.val
  have tAlg (j : Σ i, L i) : IsAlgebraic (IntermediateField.adjoin K T) (full j) :=
    algT (full j) (Set.mem_range_self (f := full) j)
  have tRange : Set.range a = T := by ext z; simp [a]
  have hNum (j : Σ i, Option (L i)) : IsAlgebraic (IntermediateField.adjoin K (Set.range a))
      (rayAnalyticBlockVector x ξ j) := by
    rw [tRange]
    rcases j with ⟨i,_ | j⟩
    · exact isAlgebraic_one
    · change IsAlgebraic (IntermediateField.adjoin K T) (full ⟨i,j⟩)
      exact tAlg (⟨i,j⟩ : Σ u, L u)
  have rank := reciprocalCompanionBasisBound subspace q hq independent f sys b hb p a tBasis fInd hNum
  have rangeB (i : I) : B i ⊆ Set.range v := fun r hr => ⟨⟨i,⟨r,hr⟩⟩, rfl⟩
  have algFull (j : Σ i, L i) : IsAlgebraic (IntermediateField.adjoin K (Set.range v)) (full j) := by
    let F₀ := IntermediateField.adjoin K (B j.1)
    let F₁ := IntermediateField.adjoin K (Set.range v)
    let le : F₀ ≤ F₁ := IntermediateField.adjoin.mono K (B j.1) (Set.range v) (rangeB j.1)
    let u : F₀ →ₐ[K] F₁ := IntermediateField.inclusion le
    letI : Algebra F₀ F₁ := u.toRingHom.toAlgebra
    haveI : IsScalarTower F₀ F₁ ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (algBlock j.1 (y j.1 j.2) (Set.mem_range_self _)).extendScalars
      (show Function.Injective (algebraMap F₀ F₁) from u.injective)
  have algA (j : T) : IsAlgebraic (IntermediateField.adjoin K (Set.range v)) (a j) := by
    obtain ⟨k,hk⟩ := tSub j.property
    change IsAlgebraic (IntermediateField.adjoin K (Set.range v)) j.val
    rw [← hk]
    exact algFull k
  have ib := rayNumericalIndependenceOfCard v a tBasis algA rank
  let r (j : Σ i, J i) : Σ i, B i := ⟨j.1, ⟨o j.1 j.2, contains j.1 (Set.mem_range_self _)⟩⟩
  have inj : Function.Injective r := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have same : i = k := congrArg Sigma.fst eq
    subst k
    have val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
    have sameJ : j = l := (ind i).injective val
    subst l
    rfl
  exact ib.comp r inj

end ArticleI.Manuscript
