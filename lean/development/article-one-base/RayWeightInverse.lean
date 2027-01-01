import RayMonomialMatrix

/-! Block weights survive invertible gauge changes. The proof uses
commutation with the projection onto each weight fibre. -/
namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem RayWeightPreserving.inverse {R S W : Type} [CommRing R] [Fintype S] [DecidableEq S]
    {w : S → W} {A B : Matrix S S R}
    (wt : RayWeightPreserving w A) (ab : A*B = 1) (ba : B*A = 1) :
    RayWeightPreserving w B := by
  classical
  intro i j ne
  let E : Matrix S S R := Matrix.diagonal (fun l => if w l = w i then 1 else 0)
  have commute : E*A = A*E := by
    ext a b
    unfold E
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases same : w a = w b
    · rw [same, mul_comm]
    · rw [wt a b same, mul_zero, zero_mul]
  have bc : B*E = E*B := by
    calc
      _ = B*E*(A*B) := by rw [ab, mul_one]
      _ = B*(E*A)*B := by noncomm_ring
      _ = B*(A*E)*B := by rw [commute]
      _ = (B*A)*E*B := by noncomm_ring
      _ = _ := by rw [ba, one_mul]
  have e := congrFun (congrFun bc i) j
  unfold E at e
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, if_neg (Ne.symm ne), if_pos rfl,
    mul_zero, one_mul] at e
  exact e.symm

end ArticleI.Manuscript
