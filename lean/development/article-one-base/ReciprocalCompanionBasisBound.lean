import ReciprocalCompanionCardinality
import RayActualFunctionalIndependence
import RayNumericHilbertBound

/-! A functionally independent selection from the companion blocks
has cardinality at most the size of a numerical transcendence basis
for the full companion tuple. -/
namespace ArticleI.Manuscript

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 120000

theorem reciprocalCompanionBasisBound (subspace : RationalPadicSubspaceTheorem)
    {I T : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype T]
    {J U : I → Type} [∀ i, Fintype (J i)] [∀ i, Fintype (U i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i^m ≠ q j^n)
    (f : ∀ i, J i → Series) (sys : ∀ i, RegularRaySystem (q i) (f i))
    (b : ℕ) (hb : 2 ≤ b) (pick : ∀ i, U i ↪ (Σ j : J i, Fin ((sys i).degree j + 1)))
    (a : T → ℂ) (numericalBasis : AlgebraicIndependent K a) :
    let L (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
    let x (i : I) (j : L i) := V (q i ^ j.2.val) (f i j.1)
    let ξ := rayBlockOrbitPoint q (1/(b:K)) 0
    (∀ i, AlgebraicIndependent K (fun j : Option (U i) => j.elim PowerSeries.X (x i ∘ pick i))) →
    (∀ j : Σ i, Option (L i), IsAlgebraic (IntermediateField.adjoin K (Set.range a))
      (rayAnalyticBlockVector x ξ j)) →
    Fintype.card (Σ i, U i) ≤ Fintype.card T := by
  classical
  dsimp only
  intro ind num
  let L (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
  let x (i : I) (j : L i) := V (q i ^ j.2.val) (f i j.1)
  let ξ := rayBlockOrbitPoint q (1/(b:K)) 0
  let inside := rayOrbitPoint_inside q 0 _ (reciprocalDisc hb) hq
  let g (i : I) := x i ∘ pick i
  let p : (Σ i, U i) ↪ (Σ i, L i) :=
    ⟨fun j => ⟨j.1, pick j.1 j.2⟩, by
      rintro ⟨i,j⟩ ⟨k,l⟩ eq
      have h : i = k := congrArg Sigma.fst eq
      subst k
      have e : j = l := (pick i).injective (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
      subst l
      rfl⟩
  have cv (i : I) (j : U i) : Converges (g i j) := (sys i).absolutelyConvergent (pick i j)
  have germ := rayActualFunctionalIndependence g cv ind ξ inside
  obtain ⟨C,M, upper⟩ := rayNumericHilbertBound a numericalBasis (rayAnalyticBlockVector x ξ) num
  exact reciprocalCompanionCardinality subspace q hq independent f sys b hb p (Fintype.card T) M C germ upper

end ArticleI.Manuscript
