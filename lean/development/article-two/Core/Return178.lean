import Core.Worked178
import Core.Collision178
namespace II178
open Polynomial
variable {K : Type} [Field K] [CharZero K]
theorem cancellation :
    let z : K := -1/2
    a z*b (z^2) = -165/316 ∧ b z*a (z^6) = 165/316 := by
  norm_num [a,b]
theorem simpleZero :
    let P : K[X] := (1+C (224/79)*X)*(1+X^2)+(1+X)*(1+C (224/79)*X^6)
    P.eval (-1/2) = 0 ∧ P.derivative.eval (-1/2) ≠ 0 := by
  norm_num [derivative_mul,derivative_pow,eval_mul,eval_add,eval_pow,map_ofNat]
end II178
