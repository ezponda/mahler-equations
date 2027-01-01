import ArticleOne.I4ContactoFirstMinorContact

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

/-- Rotating a series and multiplying it by the polynomial unit used to
clear a rotated equation preserves its order, including for the zero series. -/
theorem orderOfUnitRotation {p : ℕ} (g : Rot p) (U : Polynomial K) (unit : U.eval 0 ≠ 0)
    (V : Series) : ((U : Series) * rotate g V).order = V.order := by
  have ule : (U : Series).order = 0 := by
    by_contra h
    apply unit
    have e := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h
    rwa [Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero] at e
  have lower (g : Rot p) (V : Series) : V.order ≤ (rotate g V).order := by
    apply PowerSeries.le_order
    intro i hi
    change PowerSeries.coeff i (PowerSeries.rescale _ _) = 0
    rw [PowerSeries.coeff_rescale,PowerSeries.coeff_of_lt_order i hi,mul_zero]
  have upper := lower g⁻¹ (rotate g V)
  rw [← rotateMul,inv_mul_cancel,rotateOne] at upper
  rw [PowerSeries.order_mul,ule,zero_add]
  exact le_antisymm upper (lower g V)

set_option maxHeartbeats 1500000 in
/-- Uniform certificate for the active first elimination on actual rotated
equations. The degree constant is chosen before the input polynomial. -/
theorem rotatedFirstMinorIdentity {Y : Type} [Fintype Y] {p r : ℕ} {y : Y → Series}
    (g : Fin (Fintype.card Y+1) → Rot p) (fix : ∀ i, y i ∈ fixedMod p)
    (hy : contactList y) (f : Fin (r+1) → Series) (d : ℕ) :
    let k := Fintype.card Y+1
    let J := Blocks k r
    let φ := aeval (assign PowerSeries.X (Sum.elim y (privateRows g f)))
    ∃ (C : ℕ) (U : Fin k → Polynomial K), (∀ j, (U j).eval 0 ≠ 0) ∧
      ∀ (H : ℕ) (P : Form (Y ⊕ Fin (r+1))), Degrees H d P →
        (∃ a ∈ P.support, ∃ i, a (some (.inr i)) ≠ 0) →
        ∃ (E : Fin k → MinorRing Y J) (D : Form Y) (P' : Form J),
          (∀ j, φ (E j) = (U j : Series) *
            rotate (g j) (aeval (assign PowerSeries.X (Sum.elim y f)) P)) ∧
          D ≠ 0 ∧ P' ≠ 0 ∧ Degrees (C*(H+1)) C D ∧ Degrees (C*(H+1)) C P' ∧
          ∃ L : Fin k → MinorRing Y J,
            aeval (assign (minorZ Y J) minorSlow) D * aeval (assign (minorZ Y J) minorPrivate) P' =
              ∑ i, L i * E i := by
  obtain ⟨m,U,unit,rotateEq⟩ := rotatedMinorEquations g fix hy f d
  obtain ⟨C,eliminate⟩ := signedFirstDescentInPolynomialRing Y r (Fintype.card Y*d+d)
  let W := C*(m+1)
  refine ⟨W,U,unit,?_⟩
  intro H P degree active
  obtain ⟨E,sys,ev⟩ := rotateEq H P degree active
  obtain ⟨D,P',dNZ,pNZ,dDegree,pDegree,identity⟩ := eliminate (H+m) E sys
  have h : C*(H+m) ≤ W*(H+1) := by
    unfold W
    rw [mul_assoc]
    exact Nat.mul_le_mul_left C (by nlinarith)
  have w : C ≤ W := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  exact ⟨E,D,P',ev,dNZ,pNZ,degreesRaise dDegree h w,degreesRaise pDegree h w,identity⟩

end
end I4Contacto
