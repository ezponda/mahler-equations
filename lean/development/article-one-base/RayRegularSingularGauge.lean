import RayHomogenization

/-! The inhomogeneous constant forcing system has an explicit invertible
power series gauge. The gauge uses the original solution coordinates. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

noncomputable def raySeriesMatrix {J : Type} (A : Matrix J J K) (R : J → Series) :
    Matrix (Option J) (Option J) Series
  | none, none => 1
  | none, some _ => 0
  | some i, none => R i
  | some i, some j => PowerSeries.C (A i j)

noncomputable def rayGauge {J : Type} [DecidableEq J] (x : J → Series) :
    Matrix (Option J) (Option J) Series :=
  raySeriesMatrix (1 : Matrix J J K) x

theorem raySeriesMatrix_mul_gauge {J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix J J K) (R x : J → Series) :
    raySeriesMatrix A R * rayGauge x =
      raySeriesMatrix A (fun i => R i + ∑ j, A i j • x j) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    simp [raySeriesMatrix, rayGauge, Matrix.mul_apply, Fintype.sum_option,
      Matrix.one_apply, PowerSeries.smul_eq_C_mul, apply_ite]

theorem rayGauge_mul_seriesMatrix {J : Type} [Fintype J] [DecidableEq J]
    (x : J → Series) (A : Matrix J J K) (R : J → Series) :
    rayGauge x * raySeriesMatrix A R = raySeriesMatrix A (x + R) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    simp [raySeriesMatrix, rayGauge, Matrix.mul_apply, Fintype.sum_option,
      Matrix.one_apply, apply_ite, mul_comm]

@[simp] theorem rayGauge_zero {J : Type} [DecidableEq J] :
    rayGauge (0 : J → Series) = 1 := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    simp [rayGauge, raySeriesMatrix, Matrix.one_apply, apply_ite]

theorem rayGauge_isUnit {J : Type} [Fintype J] [DecidableEq J] (x : J → Series) :
    IsUnit (rayGauge x) := by
  refine ⟨⟨rayGauge x, rayGauge (-x), ?_, ?_⟩, rfl⟩
  · rw [show rayGauge (-x) = raySeriesMatrix 1 (-x) from rfl, rayGauge_mul_seriesMatrix,
      add_neg_cancel]
    exact rayGauge_zero
  · rw [show rayGauge x = raySeriesMatrix 1 x from rfl, rayGauge_mul_seriesMatrix,
      neg_add_cancel]
    exact rayGauge_zero

/-- After adjoining the constant one, the Mahler matrix is conjugate
to the constant block matrix by an integral power series gauge. -/
theorem rayRegularSingularGauge {J : Type} [Fintype J] [DecidableEq J] {q : ℕ} (hq : q ≠ 0)
    (x R : J → Series) (A : Matrix J J K)
    (equations : ∀ i, x i = R i + ∑ j, A i j • V q (x j)) :
    IsUnit (rayGauge x) ∧
      raySeriesMatrix A R * (rayGauge x).map (PowerSeries.expand q hq) =
        rayGauge x * raySeriesMatrix A 0 := by
  refine ⟨rayGauge_isUnit x, ?_⟩
  have dilation :
      (rayGauge x).map (PowerSeries.expand q hq) = rayGauge (fun i => V q (x i)) := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;>
      simp [rayGauge, raySeriesMatrix, Matrix.map_apply, Vexpand hq, PowerSeries.expand_C]
  rw [dilation, raySeriesMatrix_mul_gauge, rayGauge_mul_seriesMatrix, add_zero]
  congr 1
  funext i
  exact (equations i).symm

/-- The companion systems of the reciprocal proof admit this gauge
with the same convergent coordinates and no new choice of embedding. -/
theorem RegularRaySystem.regularSingularGauge {I : Type} [Fintype I] {q : ℕ}
    (hq : 2 ≤ q) {g : I → Series} (sys : RegularRaySystem q g) :
    letI := Classical.decEq (Σ i, Fin (sys.degree i + 1))
    let x : (Σ i, Fin (sys.degree i + 1)) → Series := fun j => V (q ^ j.2.val) (g j.1)
    IsUnit (rayGauge x) ∧ (∀ j, Converges (x j)) ∧
      raySeriesMatrix sys.matrix sys.forcing *
          (rayGauge x).map (PowerSeries.expand q (by omega)) =
        rayGauge x * raySeriesMatrix sys.matrix 0 := by
  let _ := Classical.decEq (Σ i, Fin (sys.degree i + 1))
  have h := rayRegularSingularGauge (show q ≠ 0 by omega) _
    sys.forcing sys.matrix sys.seriesEquation
  exact ⟨h.1, sys.absolutelyConvergent, h.2⟩

end ArticleI.Manuscript
