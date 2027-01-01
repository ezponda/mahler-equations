import NormalizedRationalSubspace

/-! A common finite list of coefficient rows for the local bases. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

noncomputable def rationalFrameRow {n : ℕ}
    (a : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) (i j : Fin n) : ℚ :=
  a (Pi.basisFun ℚ (Fin n) j) i

theorem rationalFrameRow_dot {n : ℕ}
    (a : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) (i : Fin n) (x : Fin n → ℚ) :
    (∑ j, rationalFrameRow a i j * x j) = a x i := by
  let b := Pi.basisFun ℚ (Fin n)
  conv_rhs => rw [← b.sum_repr x, map_sum]
  simp [b, rationalFrameRow, Pi.basisFun_repr, smul_eq_mul, mul_comm]

theorem rationalFrameRow_independent {n : ℕ}
    (a : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) : LinearIndependent ℚ (rationalFrameRow a) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c zero i
  let x := a.symm (Pi.basisFun ℚ (Fin n) i)
  have f (j : Fin n) : (∑ k, c k * rationalFrameRow a k j) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun zero j
  have double : (∑ k, c k * (∑ j, rationalFrameRow a k j * x j)) = 0 := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, f, zero_mul, sum_const_zero]
  simp_rw [rationalFrameRow_dot] at double
  simp only [x, LinearEquiv.apply_symm_apply, Pi.basisFun_apply] at double
  rwa [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (by simp), Pi.single_eq_same, mul_one] at double

/-- The selected local frames can all be drawn from a list of exactly
`(1 + |S|) * n` labelled rows. Duplicate forms are permitted. -/
theorem rationalFramesFromList {n : ℕ} (S : Alphabet)
    (a : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (b : S → (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) :
    ∃ (L : Fin (Fintype.card (SelectedPlace S × Fin n)) → Fin n → ℚ)
      (g : SelectedPlace S → Fin n → Fin (Fintype.card (SelectedPlace S × Fin n))),
      (∀ v, LinearIndependent ℚ (fun i => L (g v i))) ∧
      (∀ x i, (∑ j, L (g none i) j * x j) = a x i) ∧
      (∀ p x i, (∑ j, L (g (some p) i) j * x j) = b p x i) := by
  classical
  let e := Fintype.equivFin (SelectedPlace S × Fin n)
  let frame (v : SelectedPlace S) : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) := v.elim a b
  let L (k : Fin (Fintype.card (SelectedPlace S × Fin n))) : Fin n → ℚ :=
    rationalFrameRow (frame (e.symm k).1) (e.symm k).2
  refine ⟨L, fun v i => e (v, i), ?_, ?_, ?_⟩
  · intro v
    simpa [L] using rationalFrameRow_independent (frame v)
  · intro x i
    simpa [L, frame] using rationalFrameRow_dot a i x
  · intro p x i
    simpa [L, frame] using rationalFrameRow_dot (b p) i x

end ArticleI.Manuscript
