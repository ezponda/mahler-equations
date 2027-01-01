import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Affine elimination for observations over a field tower K → E → L.
The coefficient ideal lives over E. Its generating vectors live over K.
-/
noncomputable section
namespace AffineElimination
open MvPolynomial
open scoped Matrix

variable {K E L : Type*} [Field K] [Field E] [Field L]
variable {I J : Type*} [Fintype I] [Fintype J]

section Linear
variable (K) {V : Type*} [AddCommGroup V] [Module K V]

/-- Linear evaluation of a coefficient vector against a family. -/
def lin (x : I → V) : (I → K) →ₗ[K] V :=
  (Pi.basisFun K I).constr K x

@[simp] theorem lin_basis (x : I → V) (i : I) :
    lin K x (Pi.basisFun K I i) = x i :=
  Module.Basis.constr_basis _ _ _ _

theorem lin_apply (x : I → V) (c : I → K) :
    lin K x c = ∑ i, c i • x i := by
  calc
    _ = lin K x (∑ i, (Pi.basisFun K I).repr c i • Pi.basisFun K I i) := by
      rw [Module.Basis.sum_repr]
    _ = _ := by simp only [map_sum, map_smul, Pi.basisFun_repr, lin_basis]

variable {K}
omit [Fintype I] [Fintype J] in
theorem linear_descent (T : (I → K) →ₗ[K] (J → K)) (g : (I → K) →ₗ[K] V)
    (h : ∀ c, T c = 0 → g c = 0) :
    ∃ f : (J → K) →ₗ[K] V, ∀ c, f (T c) = g c := by
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨f, hf⟩ := (g.comp s).exists_extend
  refine ⟨f, fun c => ?_⟩
  have he : T (s (T.rangeRestrict c)) = T c :=
    congrArg Subtype.val (LinearMap.congr_fun hs (T.rangeRestrict c))
  have hz := h (s (T.rangeRestrict c) - c) (by rw [map_sub, he, sub_self])
  rw [map_sub, sub_eq_zero] at hz
  exact (LinearMap.congr_fun hf (T.rangeRestrict c)).trans hz

omit [Fintype J] in
theorem row_basis (M : Matrix I J K) (i : I) :
    Mᵀ.mulVecLin (Pi.basisFun K I i) = M i := by
  classical
  rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

end Linear

variable [Algebra K E]

/-- Linear polynomial in the translated variables Y_i - b_i. -/
def relation (b : I → E) (c : I → K) : MvPolynomial I E :=
  lin K (fun i => X i - C (b i)) c

theorem relation_sum (b : I → E) (c : I → K) :
    relation b c = ∑ i, C (algebraMap K E (c i)) * (X i - C (b i)) := by
  simp only [relation, lin_apply, Algebra.smul_def,
    IsScalarTower.algebraMap_apply K E (MvPolynomial I E), C_eq_algebraMap]

/-- The generating vectors are exactly the left nullspace over the small field. -/
def affineIdeal (M : Matrix I J K) (b : I → E) : Ideal (MvPolynomial I E) :=
  Ideal.span {p | ∃ c : I → K, Mᵀ *ᵥ c = 0 ∧ p = relation b c}

section Values
variable [Algebra E L] [Algebra K L] [IsScalarTower K E L]

def observe (M : Matrix I J K) (b : I → E) (ξ : J → L) (i : I) : L :=
  algebraMap E L (b i) + lin K ξ (M i)

omit [Fintype I] [Algebra K E] [IsScalarTower K E L] in
theorem observe_sum (M : Matrix I J K) (b : I → E) (ξ : J → L) (i : I) :
    observe M b ξ i = algebraMap E L (b i) + ∑ j, algebraMap K L (M i j) * ξ j := by
  simp only [observe, lin_apply, Algebra.smul_def]

theorem eval_relation (M : Matrix I J K) (b : I → E) (ξ : J → L) (c : I → K) :
    aeval (observe M b ξ) (relation b c) = lin K ξ (Mᵀ *ᵥ c) := by
  let e := (aeval (R := E) (observe M b ξ)).restrictScalars K
  have he : e.toLinearMap.comp (lin K (fun i => X i - C (b i))) =
      (lin K ξ).comp Mᵀ.mulVecLin := by
    apply (Pi.basisFun K I).ext
    intro i
    rw [LinearMap.comp_apply, lin_basis, LinearMap.comp_apply, row_basis]
    change aeval (observe M b ξ) (X i - C (b i)) = _
    rw [map_sub, aeval_X, aeval_C, observe, add_sub_cancel_left]
  exact LinearMap.congr_fun he c

end Values

/-- Substitution before specializing the unknown coordinates. -/
def subPoly (M : Matrix I J K) (b : I → E) : MvPolynomial I E →ₐ[E] MvPolynomial J E :=
  aeval (fun i => C (b i) + lin K (X : J → MvPolynomial J E) (M i))

theorem aeval_lin (R : Type*) [CommRing R] [Algebra E R] [Algebra K R] [IsScalarTower K E R]
    (x : J → R) (c : J → K) :
    aeval x (lin K (X : J → MvPolynomial J E) c) = lin K x c := by
  have he : ((aeval (R := E) x).restrictScalars K).toLinearMap.comp
      (lin K (X : J → MvPolynomial J E)) = lin K x := by
    apply (Pi.basisFun K J).ext
    intro j
    rw [LinearMap.comp_apply, lin_basis, lin_basis]
    exact aeval_X x j
  exact LinearMap.congr_fun he c


/-- The quotient map factors through the symbolic substitution. -/
theorem quotient_factor (M : Matrix I J K) (b : I → E) :
    ∃ φ : MvPolynomial J E →ₐ[E] (MvPolynomial I E ⧸ affineIdeal M b),
      φ.comp (subPoly M b) = Ideal.Quotient.mkₐ E (affineIdeal M b) := by
  let A := affineIdeal M b
  let q := Ideal.Quotient.mkₐ E A
  let g := (q.restrictScalars K).toLinearMap.comp (lin K (fun i => X i - C (b i)))
  have hg (c : I → K) (hc : Mᵀ.mulVecLin c = 0) : g c = 0 := by
    change Ideal.Quotient.mk A (relation b c) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨c, hc, rfl⟩)
  obtain ⟨f, hf⟩ := linear_descent Mᵀ.mulVecLin g hg
  let x := fun j => f (Pi.basisFun K J j)
  have hx : lin K x = f := by
    apply (Pi.basisFun K J).ext
    intro j
    rw [lin_basis]
  refine ⟨aeval x, ?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  have hi := hf (Pi.basisFun K I i)
  rw [row_basis] at hi
  change f (M i) = q (lin K (fun i => X i - C (b i)) (Pi.basisFun K I i)) at hi
  rw [lin_basis, map_sub, C_eq_algebraMap, q.commutes] at hi
  change aeval x (subPoly M b (X i)) = q (X i)
  rw [subPoly, aeval_X, map_add, aeval_C, aeval_lin (E := E), hx, hi, add_sub_cancel]

variable [Algebra E L] [Algebra K L] [IsScalarTower K E L]

omit [Fintype I] in
theorem eval_comp (M : Matrix I J K) (b : I → E) (ξ : J → L) :
    (aeval ξ).comp (subPoly M b) = aeval (observe M b ξ) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, subPoly, aeval_X, map_add, aeval_C, aeval_lin (E := E), aeval_X]
  rfl

/-- All relations, over the larger field, are generated by the small-field
left kernel. Only the original coordinates are assumed independent. -/
theorem kernel_eq (M : Matrix I J K) (b : I → E) {ξ : J → L}
    (hξ : AlgebraicIndependent E ξ) :
    RingHom.ker (aeval (R := E) (observe M b ξ)) = affineIdeal M b := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker, ← eval_comp, AlgHom.comp_apply] at hp
    have hz : subPoly M b p = 0 :=
      hξ (hp.trans (map_zero (aeval (R := E) ξ)).symm)
    obtain ⟨φ, hφ⟩ := quotient_factor M b
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by
      change Ideal.Quotient.mkₐ E (affineIdeal M b) p = 0
      rw [← hφ, AlgHom.comp_apply, hz, map_zero])
  · apply Ideal.span_le.mpr
    rintro _ ⟨c, hc, rfl⟩
    exact RingHom.mem_ker.mpr (by rw [eval_relation, hc, map_zero])

end AffineElimination
