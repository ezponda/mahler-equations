import RayMonomialMatrix

/-! Linear forms in the matrix variables for the auxiliary function.
The matrix relation is used before evaluating the linear form at the
identity or at an orbit matrix. -/

namespace ArticleI.Manuscript

open MvPolynomial
open scoped Matrix

set_option autoImplicit false

/-- Pair the row of a numerical relation with the image of the
monomial value vector under the matrix of indeterminates. -/
def rayAuxiliaryForm {A L : Type} [CommRing A] [Fintype L]
    (τ : L → A) (Y : Matrix L L A) (g : L → A) : A :=
  τ ⬝ᵥ (Y *ᵥ g)

/-- The cleared identity holds in any commutative coefficient ring.
It applies in the polynomial or analytic ring before evaluation. -/
theorem rayAuxiliaryForm_iterate {A L : Type} [CommRing A] [Fintype L]
    (τ : L → A) (Y R : Matrix L L A) (g g' : L → A) (b : A)
    (equation : g = R *ᵥ g') :
    rayAuxiliaryForm τ (b • Y) g = rayAuxiliaryForm τ ((b • Y) * R) g' := by
  unfold rayAuxiliaryForm
  rw [← Matrix.mulVec_mulVec, ← equation]

/-- At the initial point the zeroth evaluation is the original
linear relation. The identical form vanishes at the iterated point. -/
theorem rayAuxiliaryForm_propagate {A L : Type} [CommRing A] [Fintype L]
    (τ : L → A) (R : Matrix L L A) (g g' : L → A)
    (equation : g = R *ᵥ g') (zero : τ ⬝ᵥ g = 0) :
    rayAuxiliaryForm τ R g' = 0 := by
  unfold rayAuxiliaryForm
  rwa [← equation]

/-- Instantiate the iterated zero with the actual companion-system
monomials. The multidegree and the relation row are fixed before
choosing the depth. -/
theorem rayCompanionAuxiliaryForm_zero {I : Type} [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] {q : I → ℕ} {α : K}
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (y : ∀ i, ℕ → U i → ℂ)
    (equations : ∀ i s n, y i (s i) = ((M i n).map
      (orbitRegularValue embed (rayBlockOrbitPoint q α) s)).mulVec (y i (s i + n)))
    (d : I → ℕ) :
    let w := rayBlockWeight (J := U)
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let g (s : I → ℕ) (a : L) :=
      aeval (fun j : Sigma U => y j.1 (s j.1) j.2) (monomial a.val (1 : ℂ))
    ∀ τ : L → ℂ, τ ⬝ᵥ g 0 = 0 → ∀ e : I → ℕ,
      let B := rayEvaluatedBlockMatrix M 0 e
      let hB : RayWeightPreserving w B :=
        rayBlockDiagonal_preservesDegree (fun i => (M i (e i)).map
          (orbitRegularValue embed (rayBlockOrbitPoint q α) 0))
      rayAuxiliaryForm τ (rayMonomialMatrix w d B hB) (g e) = 0 := by
  dsimp only
  intro τ initial e
  let _ : Fintype (RayGradeMonomials (rayBlockWeight (J := U)) d) :=
    @Fintype.ofFinite _ (rayBlockGrade_finite d)
  have equation := rayCompanionMonomialEquation M y equations d 0 e
  simp only [zero_add] at equation
  exact rayAuxiliaryForm_propagate _ _ _ _ equation initial

end ArticleI.Manuscript
