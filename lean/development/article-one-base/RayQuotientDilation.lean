import RayRationalReflection
import Exact.Denominators
import RayConstantMatrix

/-! Mahler dilation acts injectively on classes modulo rational series.
The span of the companion classes is stable under that action. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4700000

noncomputable def rayDilationLinear (q : ℕ) (pos : 0 < q) : Series →ₗ[K] Series :=
  (PowerSeries.expand q pos.ne').toLinearMap

theorem rayDilationLinear_apply (q : ℕ) (pos : 0 < q) (f : Series) :
    rayDilationLinear q pos f = V q f := (Vexpand pos.ne' f).symm

noncomputable def rayQuotientDilation (q : ℕ) (pos : 0 < q) : Classes →ₗ[K] Classes :=
  rational.liftQ (cl.comp (rayDilationLinear q pos)) (by
    intro f hf
    change cl (rayDilationLinear q pos f) = 0
    rw [rayDilationLinear_apply]
    apply (Submodule.Quotient.mk_eq_zero rational).mpr
    obtain ⟨N,D,h⟩ := hf
    exact ⟨_,_,repTranslate pos h⟩)

theorem rayQuotientDilation_apply (q : ℕ) (pos : 0 < q) (f : Series) :
    rayQuotientDilation q pos (cl f) = cl (V q f) := by
  change rational.liftQ (cl.comp (rayDilationLinear q pos)) _ (Submodule.Quotient.mk f) = _
  rw [Submodule.liftQ_apply, LinearMap.comp_apply, rayDilationLinear_apply]

theorem rayQuotientDilation_injective (q : ℕ) (pos : 0 < q) :
    Function.Injective (rayQuotientDilation q pos) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨f,rfl⟩ := (Submodule.Quotient.mk_surjective rational) a
  change rayQuotientDilation q pos (cl f) = 0 at ha
  rw [rayQuotientDilation_apply] at ha
  exact (Submodule.Quotient.mk_eq_zero rational).mpr
    (rayRationalReflection q pos f ((Submodule.Quotient.mk_eq_zero rational).mp ha))

theorem rayCompanionSpan_stable {J : Type} [Fintype J] (q : ℕ) (pos : 0 < q)
    (x R : J → Series) (A : Matrix J J K) (unit : Function.Bijective A.mulVec)
    (rat : ∀ i, R i ∈ rational)
    (eq : ∀ i, x i = R i + ∑ j, A i j • V q (x j)) :
    let W := Submodule.span K (Set.range (cl ∘ x))
    ∀ a ∈ W, rayQuotientDilation q pos a ∈ W := by
  classical
  dsimp only
  let W := Submodule.span K (Set.range (cl ∘ x))
  let M := rayQuotientDilation q pos
  let v (i : J) := cl (V q (x i))
  have rows (i : J) : cl (x i) = ∑ j, A i j • v j := by
    have zero : cl (R i) = 0 := (Submodule.Quotient.mk_eq_zero rational).mpr (rat i)
    rw [eq i, map_add, map_sum, zero, zero_add]
    simp only [map_smul, v]
  have exist (i : J) : ∃ c : J → K, ∀ j, (∑ k, c k * A k j) = if j = i then 1 else 0 := by
    have g : Function.Injective A.mulVec := unit.injective
    have unitA : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp g
    have unitAt : IsUnit A.transpose := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp unitA
    have surj := Matrix.mulVec_surjective_iff_isUnit.mpr unitAt
    obtain ⟨c,hc⟩ := surj (Pi.single i 1)
    exact ⟨c, fun j => by simpa [Matrix.mulVec, dotProduct, mul_comm, Pi.single_apply] using congrFun hc j⟩
  have memV (i : J) : v i ∈ W := by
    obtain ⟨c,hc⟩ := exist i
    have member : ∑ j, c j • cl (x j) ∈ W := W.sum_mem fun j _ => W.smul_mem _
      (Submodule.subset_span (Set.mem_range_self j))
    have combine : ∑ j, c j • cl (x j) = v i := by
      simp_rw [rows, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, hc]
      simp [v]
    exact combine ▸ member
  suffices W ≤ W.comap M from fun _ ha => this ha
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change M (cl (x i)) ∈ W
  rw [rayQuotientDilation_apply]
  exact memV i

end ArticleI.Manuscript
