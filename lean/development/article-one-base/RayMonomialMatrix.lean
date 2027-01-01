import RayBlockMonomialAction
import RayCompanionCocycle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Finite monomial coordinates for the weighted polynomial action.
Taking the transpose of the pullback matrix gives the forward matrix
of the monomial values in §§7.2.1 and 9.1. -/
namespace ArticleI.Manuscript
open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

abbrev RayGradeMonomials {S M : Type} [AddCommMonoid M] (w : S → M) (d : M) :=
  {a : S →₀ ℕ // Finsupp.weight w a = d}

/-- For block multidegrees every exponent is bounded by the degree
in its own block, including degree zero and empty blocks. -/
theorem rayBlockGrade_finite {I : Type} [Fintype I] [DecidableEq I] {U : I → Type}
    [∀ i, Fintype (U i)] (d : I → ℕ) :
    Finite (RayGradeMonomials (rayBlockWeight (J := U)) d) := by
  let bound (a : RayGradeMonomials (rayBlockWeight (J := U)) d) (i : Sigma U) :
      Fin (d i.1 + 1) := ⟨a.val i, by
    have read := congrFun a.property i.1
    rw [rayBlockWeight_eq_blockDegree] at read
    apply Nat.lt_succ_of_le
    rw [← read]
    exact Finset.single_le_sum (f := fun j : U i.1 => a.val ⟨i.1,j⟩) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i.2)⟩
  apply Finite.of_injective bound
  intro a b eq
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  exact congrArg Fin.val (congrFun eq i)

/-- The normalized monomial basis of an exact multidegree. -/
noncomputable def rayGradeBasis (A : Type) [CommRing A] {S M : Type} [AddCommMonoid M]
    (w : S → M) (d : M) :
    Module.Basis (RayGradeMonomials w d) A (weightedHomogeneousSubmodule A w d) :=
  (basisRestrictSupport A {a | Finsupp.weight w a = d}).map
    (LinearEquiv.ofEq _ _ (weightedHomogeneousSubmodule_eq_finsupp_supported A w d).symm)

theorem rayGradeBasis_coeff (A : Type) [CommRing A] {S M : Type} [AddCommMonoid M]
    (w : S → M) (d : M) (P : weightedHomogeneousSubmodule A w d) (a : RayGradeMonomials w d) :
    (rayGradeBasis A w d).repr P a = P.val.coeff a.val := by
  rfl

theorem rayGradeBasis_monomial (A : Type) [CommRing A] {S M : Type} [AddCommMonoid M]
    (w : S → M) (d : M) (a : RayGradeMonomials w d) :
    (rayGradeBasis A w d a).val = (monomial a.val (1 : A) : MvPolynomial S A) := by
  classical
  let P : weightedHomogeneousSubmodule A w d :=
    ⟨monomial a.val 1, isWeightedHomogeneous_monomial w a.val 1 a.property⟩
  have rep : (rayGradeBasis A w d).repr P = Finsupp.single a 1 := by
    ext b
    rw [rayGradeBasis_coeff]
    change (monomial a.val (1 : A)).coeff b.val = Finsupp.single a 1 b
    by_cases eq : a = b
    · subst b
      simp
    · have ne : a.val ≠ b.val := fun h => eq (Subtype.ext h)
      simp [coeff_monomial, ne, Ne.symm eq]
  have eq : rayGradeBasis A w d a = P :=
    (rayGradeBasis A w d).repr.injective (by rw [Module.Basis.repr_self, rep])
  exact congrArg Subtype.val eq

/-- The forward monomial matrix is the transpose of the coordinate
matrix of polynomial pullback. -/
noncomputable def rayMonomialMatrix {A S M : Type} [CommRing A] [Fintype S] [AddCommMonoid M]
    (w : S → M) (d : M) [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)] (B : Matrix S S A) (hB : RayWeightPreserving w B) :
    Matrix (RayGradeMonomials w d) (RayGradeMonomials w d) A :=
  Matrix.transpose (LinearMap.toMatrix (rayGradeBasis A w d) (rayGradeBasis A w d) (rayHomogeneousAction w d B hB))

theorem rayMonomialMatrix_entry {A S M : Type} [CommRing A] [Fintype S] [AddCommMonoid M]
    (w : S → M) (d : M) [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)] (B : Matrix S S A) (hB : RayWeightPreserving w B)
    (a b : RayGradeMonomials w d) :
    rayMonomialMatrix w d B hB a b = (rayMatrixSubstitution B (monomial a.val 1)).coeff b.val := by
  rw [rayMonomialMatrix, Matrix.transpose_apply, LinearMap.toMatrix_apply, rayGradeBasis_coeff]
  change (rayMatrixSubstitution B (rayGradeBasis A w d a).val).coeff b.val = _
  rw [rayGradeBasis_monomial]

theorem rayMonomialMatrix_mul {A S M : Type} [CommRing A] [Fintype S] [AddCommMonoid M]
    (w : S → M) (d : M) [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (B D : Matrix S S A) (hB : RayWeightPreserving w B) (hD : RayWeightPreserving w D) :
    rayMonomialMatrix w d (B*D) (hB.mul hD) =
      rayMonomialMatrix w d B hB * rayMonomialMatrix w d D hD := by
  unfold rayMonomialMatrix
  rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_comp, rayHomogeneousAction_comp]

theorem rayMonomialMatrix_one {A S M : Type} [CommRing A] [Fintype S] [DecidableEq S]
    [AddCommMonoid M] (w : S → M) (d : M) [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (hp : RayWeightPreserving w (1 : Matrix S S A)) :
    rayMonomialMatrix w d 1 hp = 1 := by
  unfold rayMonomialMatrix
  rw [rayHomogeneousAction_one, LinearMap.toMatrix_id, Matrix.transpose_one]

private theorem rayMatrixSubstitution_aeval {A S : Type} [CommRing A] [Fintype S]
    (B : Matrix S S A) (y : S → A) (P : MvPolynomial S A) :
    aeval y (rayMatrixSubstitution B P) = aeval (B.mulVec y) P := by
  have eq : (aeval y).comp (rayMatrixSubstitution B) = aeval (B.mulVec y) := by
    ext i : 1
    simp [rayMatrixSubstitution, Matrix.mulVec, dotProduct]
  exact DFunLike.congr_fun eq P

/-- The forward monomial values satisfy the exact induced matrix
equation. The proof holds for the actual monomial tuple in any
commutative coefficient ring. -/
theorem rayMonomialMatrix_value {A S M : Type} [CommRing A] [Fintype S] [AddCommMonoid M]
    (w : S → M) (d : M) [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)]
    (B : Matrix S S A) (hB : RayWeightPreserving w B) (y : S → A) :
    (fun a : RayGradeMonomials w d => aeval (B.mulVec y) (monomial a.val (1 : A))) =
      (rayMonomialMatrix w d B hB).mulVec (fun b => aeval y (monomial b.val (1 : A))) := by
  funext a
  let P := rayHomogeneousAction w d B hB (rayGradeBasis A w d a)
  have read : P.val = rayMatrixSubstitution B (monomial a.val 1) := by
    change rayMatrixSubstitution B (rayGradeBasis A w d a).val = _
    rw [rayGradeBasis_monomial]
  have sum := congrArg (fun Q : weightedHomogeneousSubmodule A w d => aeval y Q.val)
    ((rayGradeBasis A w d).sum_repr P)
  have evaluated : aeval (B.mulVec y) (monomial a.val (1 : A)) = aeval y P.val := by
    rw [read]
    exact (rayMatrixSubstitution_aeval B y (monomial a.val 1)).symm
  rw [evaluated]
  have evalSum : (∑ b, (rayGradeBasis A w d).repr P b * aeval y (monomial b.val (1 : A))) =
      aeval y P.val := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul,
      rayGradeBasis_monomial] using sum
  rw [← evalSum]
  simp only [Matrix.mulVec, dotProduct, rayMonomialMatrix_entry, rayGradeBasis_coeff, read]

/-- Inducing the monomial matrix commutes with all coefficient maps. -/
theorem rayMonomialMatrix_map {A R S M : Type} [CommRing A] [CommRing R] [Fintype S]
    [AddCommMonoid M] (w : S → M) (d : M) [Fintype (RayGradeMonomials w d)]
    [DecidableEq (RayGradeMonomials w d)] (B : Matrix S S A) (hB : RayWeightPreserving w B)
    (f : A →+* R) :
    let hmap : RayWeightPreserving w (B.map f) := fun i j ne => by
      change f (B i j) = 0
      rw [hB i j ne, map_zero]
    (rayMonomialMatrix w d B hB).map f = rayMonomialMatrix w d (B.map f) hmap := by
  let hmap : RayWeightPreserving w (B.map f) := fun i j ne => by
    change f (B i j) = 0
    rw [hB i j ne, map_zero]
  have commute : (MvPolynomial.map f).comp (rayMatrixSubstitution B).toRingHom =
      (rayMatrixSubstitution (B.map f)).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      simp
    · intro i
      simp [RingHom.comp_apply, Matrix.map_apply]
  apply Matrix.ext
  intro a b
  change f (rayMonomialMatrix w d B hB a b) = rayMonomialMatrix w d (B.map f) hmap a b
  rw [rayMonomialMatrix_entry, rayMonomialMatrix_entry, ← coeff_map]
  have eq := DFunLike.congr_fun commute (monomial a.val (1 : A))
  change MvPolynomial.map f (rayMatrixSubstitution B (monomial a.val (1 : A))) =
    rayMatrixSubstitution (B.map f) (MvPolynomial.map f (monomial a.val (1 : A))) at eq
  rw [eq, MvPolynomial.map_monomial, map_one]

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

/-- The actual companion value equations imply the finite monomial
value equation at every pair of depths, with precisely the labelled
multidegree used by the lifting argument. -/
theorem rayCompanionMonomialEquation {I : Type} [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ i, Fintype (U i)] {q : I → ℕ} {α : K}
    (M : ∀ i, ℕ → Matrix (U i) (U i) (RayOrbitRing q α))
    (y : ∀ i, ℕ → U i → ℂ)
    (equations : ∀ i s n, y i (s i) = ((M i n).map
      (orbitRegularValue embed (rayBlockOrbitPoint q α) s)).mulVec (y i (s i+n)))
    (d s e : I → ℕ) :
    let w := rayBlockWeight (J := U)
    let L := RayGradeMonomials w d
    letI : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
    letI : DecidableEq L := Classical.decEq L
    let z (x : I → ℕ) (j : Sigma U) := y j.1 (x j.1) j.2
    let B := rayEvaluatedBlockMatrix M s e
    let hB : RayWeightPreserving w B :=
      rayBlockDiagonal_preservesDegree (fun i => (M i (e i)).map
        (orbitRegularValue embed (rayBlockOrbitPoint q α) s))
    (fun a : L => aeval (z s) (monomial a.val (1 : ℂ))) =
      (rayMonomialMatrix w d B hB).mulVec
        (fun a : L => aeval (z (s+e)) (monomial a.val (1 : ℂ))) := by
  let w := rayBlockWeight (J := U)
  let L := RayGradeMonomials w d
  let _ : Fintype L := @Fintype.ofFinite L (rayBlockGrade_finite d)
  let _ : DecidableEq L := Classical.decEq L
  let z (x : I → ℕ) (j : Sigma U) := y j.1 (x j.1) j.2
  have equation : z s = (rayEvaluatedBlockMatrix M s e).mulVec (z (s+e)) := by
    funext j
    rcases j with ⟨i, u⟩
    rw [rayEvaluatedBlockMatrix, rayBlockDiagonal_mulVec]
    exact congrFun (equations i s (e i)) u
  change (fun a : RayGradeMonomials (rayBlockWeight (J := U)) d => aeval (z s) (monomial a.val (1 : ℂ))) = _
  rw [equation]
  exact rayMonomialMatrix_value _ _ _ _ _

end ArticleI.Manuscript
