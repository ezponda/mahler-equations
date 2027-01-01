import ReciprocalAlgebraicMonomialLift
import RayMonomialRankComparison

/-! Comparison of the functional and numerical multigraded Hilbert
functions for the actual companion systems at a reciprocal integer. -/
namespace ArticleI.Manuscript

open Filter MvPolynomial
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 120000
set_option linter.style.haveILetI false

noncomputable def rayCompanionMonomialGerms
    {I : Type} [Fintype I] [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (f : ∀ i, J i → Series)
    (sys : ∀ i, RegularRaySystem (q i) (f i))
    (b : ℕ) (hb : 2 ≤ b) (d : I → ℕ) :
    let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
    let w := rayBlockWeight (J := fun i => Option (T i))
    RayGradeMonomials w d → rayAnalyticGermRing (rayBlockOrbitPoint q (1/(b:K)) 0) :=
  let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
  let x (i : I) (j : T i) := V (q i ^ j.2.val) (f i j.1)
  let ξ := rayBlockOrbitPoint q (1/(b:K)) 0
  fun j => rayAnalyticGermOf ξ (fun z => rayAnalyticBlockMonomials x z d j)
    (rayAnalyticBlockMonomials_analytic x (fun i => (sys i).absolutelyConvergent) ξ
      (rayOrbitPoint_inside q 0 _ (reciprocalDisc hb) hq) d j)

theorem reciprocalMonomialRanks (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i^m ≠ q j^n)
    (f : ∀ i, J i → Series) (sys : ∀ i, RegularRaySystem (q i) (f i))
    (b : ℕ) (hb : 2 ≤ b) (d : I → ℕ) :
    let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
    let x (i : I) (j : T i) := V (q i ^ j.2.val) (f i j.1)
    let w := rayBlockWeight (J := fun i => Option (T i))
    let L := RayGradeMonomials w d
    let ξ := rayBlockOrbitPoint q (1/(b:K)) 0
    let G := rayAnalyticGermRing ξ
    let F := FractionRing (MvPolynomial I K)
    let E := FractionRing G
    letI : Algebra F E := (rayGermFunctionField ξ).toAlgebra
    let A := algebraicClosure F E
    letI : Algebra A E := A.toAlgebra
    Module.finrank A (Submodule.span A (Set.range fun j : L =>
      algebraMap G E (rayCompanionMonomialGerms q hq f sys b hb d j))) ≤
      Module.finrank K (Submodule.span K (Set.range (rayAnalyticBlockMonomials x ξ d))) := by
  classical
  dsimp only
  let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
  let x (i : I) (j : T i) := V (q i ^ j.2.val) (f i j.1)
  let w := rayBlockWeight (J := fun i => Option (T i))
  let L := RayGradeMonomials w d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  let ξ := rayBlockOrbitPoint q (1/(b:K)) 0
  by_cases h : Nonempty L
  · letI : Nonempty L := h
    apply rayMonomialRankComparison ξ (rayAnalyticBlockMonomials x ξ d)
      (rayCompanionMonomialGerms q hq f sys b hb d)
    intro τ numeric
    exact reciprocalAlgebraicMonomialLift subspace q hq independent f sys b hb d τ numeric
  · letI : IsEmpty L := not_nonempty_iff.mp h
    rw [Set.range_eq_empty _, Submodule.span_empty, finrank_bot]
    exact Nat.zero_le _

end ArticleI.Manuscript
