import Core.Return156
noncomputable section
namespace II157
open Polynomial II154.Raw
variable {K : Type} [Field K] {R : Subring K}

def mulX (P : Polynomial R) (a i : Fin P.natDegree) :=
  ((Polynomial.X*Polynomial.X^i.val) %ₘ P).coeff a.val

theorem transfer (P : Polynomial R) (p : P.Monic) (p0 : 0 < P.natDegree)
    (J : ℕ) (x : K) (hx : (X-C x)^(J+1) ∣ P.map R.subtype) (r : ℕ) (hr : r ≤ J)
    (i : Fin P.natDegree) :
    (∑ a, mon x a.val r * (mulX P a i : K)) =
      x * mon x i.val r + if 0 < r then mon x i.val (r-1) else 0 := by
  unfold mulX
  rw [← rect1 P _ p p0 J x hx r hr]
  simp only [jet,mon,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_pow,
    taylor_apply,mul_comp,X_comp,add_mul,coeff_add,coeff_C_mul]
  rw [add_comm]
  cases r <;> simp
end II157
