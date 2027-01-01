import Core.World155
noncomputable section
namespace II156
open II150 II105
variable {C Ω E : Type} [Field C] [Field Ω] [Field E] {n : ℕ}

theorem germ_factor (y : Fin n → PowerSeries C) (p : Polynomial C) :
    germ y (Polynomial.aeval (MvPolynomial.X none : TestPoly C n) p) =
      algebraMap (Polynomial C) (PowerSeries C) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [germ,map_add] at *; rw [hp,hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [germ]
    change _ = (Polynomial.C c).toPowerSeries * (Polynomial.X : Polynomial C).toPowerSeries ^ k
    rw [Polynomial.coe_C, Polynomial.coe_X]

theorem rationalize_factor (n : ℕ) (p : Polynomial C) :
    rationalize (Polynomial.aeval (MvPolynomial.X none : TestPoly C n) p) =
      MvPolynomial.C (algebraMap (Polynomial C) (RatFunc C) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [rationalize]

theorem eval_factor (w : World C Ω E) (z : Fin n → Ω) (p : Polynomial C) :
    MvPolynomial.eval₂Hom w.c (fun u => u.elim w.x z)
      (Polynomial.aeval (MvPolynomial.X none : TestPoly C n) p) =
      p.eval₂ w.c w.x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Polynomial.eval₂_add,hp,hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [Polynomial.eval₂_mul]
end II156
