import RayRectangularLowerBound
import RayMonomialWords
import RayHilbertGrowth
import Mathlib.Data.List.OfFn

/-! From the two multigraded Hilbert bounds to the cardinality bound
for a selected family of the actual companion coordinates. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 120000
set_option linter.style.haveILetI false

theorem rayBoundedWordSpan_finite {K E S : Type} [Field K] [Field E] [Algebra K E]
    [Fintype S] (y : S → E) (n : ℕ) :
    Module.Finite K (Submodule.span K {z : E | ∃ w : List S, w.length ≤ n ∧ (w.map y).prod = z}) := by
  classical
  let W := Σ m : Fin (n+1), Fin m.val → S
  let read (w : W) := ((List.ofFn w.2).map y).prod
  apply Module.Finite.span_of_finite
  apply (Set.finite_range read).subset
  rintro _ ⟨l, bound, rfl⟩
  refine ⟨⟨⟨l.length, Nat.lt_succ_of_le bound⟩, l.get⟩, ?_⟩
  change ((List.ofFn l.get).map y).prod = (l.map y).prod
  rw [List.ofFn_get]

theorem reciprocalCompanionCardinality (subspace : RationalPadicSubspaceTheorem)
    {I U : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype U]
    {J : I → Type} [∀ i, Fintype (J i)] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i^m ≠ q j^n)
    (f : ∀ i, J i → Series) (sys : ∀ i, RegularRaySystem (q i) (f i))
    (b : ℕ) (hb : 2 ≤ b) (pick : U ↪ (Σ i, Σ j : J i, Fin ((sys i).degree j + 1)))
    (t M C : ℕ) :
    let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
    let x (i : I) (j : T i) := V (q i ^ j.2.val) (f i j.1)
    let ξ := rayBlockOrbitPoint q (1/(b:K)) 0
    let G := rayAnalyticGermRing ξ
    let F := FractionRing (MvPolynomial I K)
    let E := FractionRing G
    letI : Algebra F E := (rayGermFunctionField ξ).toAlgebra
    let A := algebraicClosure F E
    letI : Algebra A E := A.toAlgebra
    let inside := rayOrbitPoint_inside q 0 _ (reciprocalDisc hb) hq
    AlgebraicIndependent A (fun k : U =>
      algebraMap G E (raySeparateGerm ξ inside (pick k).1 (x (pick k).1 (pick k).2)
        ((sys (pick k).1).absolutelyConvergent (pick k).2))) →
    (∀ n : ℕ, Module.finrank K (Submodule.span K
      {z : ℂ | ∃ w : List (Σ i, Option (T i)), w.length ≤ n ∧
          (w.map (rayAnalyticBlockVector x ξ)).prod = z}) ≤ M*(C*n+1)^t) →
    Fintype.card U ≤ t := by
  classical
  dsimp only
  intro ind upper
  let T (i : I) := Σ j : J i, Fin ((sys i).degree j + 1)
  let x (i : I) (j : T i) := V (q i ^ j.2.val) (f i j.1)
  let ξ := rayBlockOrbitPoint q (1/(b:K)) 0
  let total := ∑ i, Fintype.card (T i)
  apply rayHilbertExponent (M := M) (C := C*total)
  intro H
  let d (i : I) := Fintype.card (T i)*H
  have low := rayRectangularLowerBound x (fun i => (sys i).absolutelyConvergent) ξ
    (rayOrbitPoint_inside q 0 _ (reciprocalDisc hb) hq) pick H ind
  have compared := reciprocalMonomialRanks subspace q hq independent f sys b hb d
  have range := rayBlockMonomials_inWords x ξ d
  let W := {z : ℂ | ∃ w : List (Σ i, Option (T i)), w.length ≤ ∑ i, d i ∧
    (w.map (rayAnalyticBlockVector x ξ)).prod = z}
  haveI : Module.Finite K (Submodule.span K W) :=
    rayBoundedWordSpan_finite (rayAnalyticBlockVector x ξ) (∑ i, d i)
  have inclusion : Submodule.span K (Set.range (rayAnalyticBlockMonomials x ξ d)) ≤ Submodule.span K W :=
    Submodule.span_mono range
  have degree : (∑ i, d i) = total*H := by rw [Finset.sum_mul]
  have last : Module.finrank K (Submodule.span K W) ≤ M*(C*(∑ i, d i)+1)^t := upper _
  rw [degree, ← mul_assoc] at last
  exact low.trans (compared.trans ((Submodule.finrank_mono inclusion).trans last))

end ArticleI.Manuscript
