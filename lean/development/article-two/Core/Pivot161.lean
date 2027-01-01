import Core.Main159
import Core.MatrixMore157
namespace II161
open II119 II157
variable {K L : Type} [Field K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L}
theorem pivot (P : Polynomial (base l j)) (p : P.Monic) (p0 : 0 < P.natDegree)
    (h : IsUnit (P.coeff 0)) {F : Type} [Field F] [CharP F l]
    (ρ : base l j →+* F) (z : F) (hz : z ≠ 0) (n : ℕ) :
    IsUnit (Matrix.of fun a b => (ρ (II157.mulX P a b) * z) ^ (l^n)) := by
  have t := (invertibleX P p p0 h).map ρ.mapMatrix
  have u : IsUnit (z • ρ.mapMatrix (Matrix.of (mulX P))) := t.smul (Units.mk0 z hz)
  have e : Matrix.of (fun a b => (ρ (II157.mulX P a b) * z) ^ (l^n)) =
      (iterateFrobenius F l n).mapMatrix (z • ρ.mapMatrix (Matrix.of (mulX P))) := by
    ext a b
    simp [RingHom.mapMatrix_apply,iterateFrobenius_def,mul_comm]
  rw [e]
  exact u.map _
end II161
