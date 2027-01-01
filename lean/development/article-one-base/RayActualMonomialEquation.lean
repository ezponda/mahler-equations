import RayAnalyticOrbitCompatibility
import RayAuxiliaryForm

/-! The auxiliary factor is unchanged under the analytic cocycle
of the actual block monomials throughout the unit polydisc. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

noncomputable def rayAnalyticBlockMatrix {I : Type} [DecidableEq I] {J : I → Type}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K)
    (z : I → ℂ) (e : I → ℕ) :
    Matrix (Σ i, Option (J i)) (Σ i, Option (J i)) ℂ :=
  Matrix.blockDiagonal' (fun i => rayAnalyticCompanionIterate (q i) (R i) (A i) (z i) (e i))

noncomputable def rayAnalyticBlockVector {I : Type} {J : I → Type}
    (x : ∀ i, J i → Series) (z : I → ℂ) : (Σ i, Option (J i)) → ℂ :=
  fun i => rayAnalyticCompanionVector (x i.1) (z i.1) i.2

theorem rayAnalyticBlockMatrix_weight {I : Type} [DecidableEq I] {J : I → Type}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (R : ∀ i, J i → Series) (A : ∀ i, Matrix (J i) (J i) K)
    (z : I → ℂ) (e : I → ℕ) :
    RayWeightPreserving rayBlockWeight (rayAnalyticBlockMatrix q R A z e) :=
  rayBlockDiagonal_preservesDegree _

private theorem rayBlockDiagonal_mulVec {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] (B : ∀ i, Matrix (U i) (U i) A)
    (y : Sigma U → A) (i : I) (j : U i) :
    (Matrix.blockDiagonal' B).mulVec y ⟨i,j⟩ = (B i).mulVec (fun l => y ⟨i,l⟩) j := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro l _ different
    apply Finset.sum_eq_zero
    intro u _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ different.symm, zero_mul]
  · simp

theorem rayAnalyticBlockEquation {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (x R : ∀ i, J i → Series)
    (A : ∀ i, Matrix (J i) (J i) K)
    (conv : ∀ i j, Converges (x i j)) (convR : ∀ i j, Converges (R i j))
    (eqs : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l))
    (z : I → ℂ) (inside : ∀ i, ‖z i‖ < 1) (e : I → ℕ) :
    rayAnalyticBlockVector x z =
      (rayAnalyticBlockMatrix q R A z e).mulVec (rayAnalyticBlockVector x (rayCoordinateAdvance q e z)) := by
  funext j
  rcases j with ⟨i,u⟩
  rw [rayAnalyticBlockMatrix, rayBlockDiagonal_mulVec]
  exact congrFun (rayAnalyticCompanionIterate_value (by have := hq i; omega) (x i) (R i) (A i)
    (conv i) (convR i) (eqs i) (z i) (inside i) (e i)) u

noncomputable def rayAnalyticBlockMonomials {I : Type} [DecidableEq I] {J : I → Type}
    (x : ∀ i, J i → Series) (z : I → ℂ) (d : I → ℕ)
    (a : RayGradeMonomials (rayBlockWeight (J := fun i => Option (J i))) d) : ℂ :=
  aeval (rayAnalyticBlockVector x z) (monomial a.val (1 : ℂ))

theorem rayAnalyticMonomialEquation {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (x R : ∀ i, J i → Series)
    (A : ∀ i, Matrix (J i) (J i) K)
    (conv : ∀ i j, Converges (x i j)) (convR : ∀ i j, Converges (R i j))
    (eqs : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l))
    (z : I → ℂ) (inside : ∀ i, ‖z i‖ < 1) (e d : I → ℕ) :
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let B := rayAnalyticBlockMatrix q R A z e
    let hB : RayWeightPreserving w B := rayAnalyticBlockMatrix_weight q R A z e
    rayAnalyticBlockMonomials x z d =
      (rayMonomialMatrix w d B hB).mulVec (rayAnalyticBlockMonomials x (rayCoordinateAdvance q e z) d) := by
  dsimp only
  let L := RayGradeMonomials (rayBlockWeight (J := fun i => Option (J i))) d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  unfold rayAnalyticBlockMonomials
  conv_lhs => rw [rayAnalyticBlockEquation q hq x R A conv convR eqs z inside e]
  exact rayMonomialMatrix_value _ _ _ _ _

theorem rayAuxiliaryForm_sum {L : Type} [Fintype L]
    (τ : L → ℂ) (Y : Matrix L L ℂ) (g : L → ℂ) :
    rayAuxiliaryForm τ Y g = ∑ ij : L × L, (Y ij.1 ij.2 * τ ij.1) * g ij.2 := by
  classical
  rw [Fintype.sum_prod_type, rayAuxiliaryForm, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rayAnalyticMonomialAuxiliaryForm_conserved {I : Type} [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (x R : ∀ i, J i → Series)
    (A : ∀ i, Matrix (J i) (J i) K)
    (conv : ∀ i j, Converges (x i j)) (convR : ∀ i j, Converges (R i j))
    (eqs : ∀ i j, x i j = R i j + ∑ l, A i j l • V (q i) (x i l))
    (z : I → ℂ) (inside : ∀ i, ‖z i‖ < 1) (e d : I → ℕ) :
    let w := rayBlockWeight (J := fun i => Option (J i))
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let B := rayAnalyticBlockMatrix q R A z e
    let hB : RayWeightPreserving w B := rayAnalyticBlockMatrix_weight q R A z e
    ∀ (τ : L → K) (N : Matrix L L ℂ),
      let Y := N * rayMonomialMatrix w d B hB
      (∑ ij : L × L, (Y ij.1 ij.2 * embed (τ ij.1)) *
        rayAnalyticBlockMonomials x (rayCoordinateAdvance q e z) d ij.2) =
      rayAuxiliaryForm (embed ∘ τ) N (rayAnalyticBlockMonomials x z d) := by
  dsimp only
  intro τ N
  let L := RayGradeMonomials (rayBlockWeight (J := fun i => Option (J i))) d
  letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  letI : DecidableEq L := Classical.decEq L
  let B : Matrix L L ℂ :=
    rayMonomialMatrix rayBlockWeight d (rayAnalyticBlockMatrix q R A z e)
      (rayAnalyticBlockMatrix_weight q R A z e)
  let v := rayAnalyticBlockMonomials x (rayCoordinateAdvance q e z) d
  calc
    _ = rayAuxiliaryForm (embed ∘ τ) (N*B) v := (rayAuxiliaryForm_sum (embed ∘ τ) (N*B) v).symm
    _ = _ := by
      have eq := rayAnalyticMonomialEquation q hq x R A conv convR eqs z inside e d
      have law := rayAuxiliaryForm_iterate (embed ∘ τ) N B _ v 1 eq
      simpa only [one_smul] using law.symm

end ArticleI.Manuscript
