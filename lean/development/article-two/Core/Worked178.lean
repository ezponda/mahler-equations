import Core.Ideal178
import Core.Paths178
import Core.Rank178
noncomputable section
namespace II178
open Polynomial II106 II175 II177 A152
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]

open scoped Classical
def degree (f : PowerSeries K) (z : K) :=
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range ![V f z,V f (z^4),V f (z^36)]))

theorem worked
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : PowerSeries K) (hf : Eqn f) :
    degree f α = if middle α = 0 then 2 else 3 :=
  rankThree _ _ _ _ (first α) (middle α) (last α) (rest α)
    (coordinates j α hK hU hL ha hz f hf) (two f hf α hz)

theorem numbers
    (j : K →+* L) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (f : PowerSeries K) (hf : Eqn f) :
    degree f (2/3) = 3 ∧ degree f (-1/2) = 2 := by
  constructor
  · rw [worked j _ hK hU hL ?_ ?_ f hf] <;> norm_num [map_ofNat,norm_div,Complex.norm_ofNat,middle,a,b]
  · rw [worked j _ hK hU hL ?_ ?_ f hf] <;> norm_num [map_ofNat,norm_div,Complex.norm_ofNat,middle,a,b]

theorem printedIdeal
    (j : K →+* L) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (f : PowerSeries K) (hf : Eqn f) :
    let z : K := -1/2
    RingHom.ker (MvPolynomial.aeval (R:=K) ![V f z,V f (z^4),V f (z^36)]) =
      Ideal.span {MvPolynomial.X 0 - (MvPolynomial.C (-4625/9954 : K) +
        MvPolynomial.C (-4455/6241 : K) * MvPolynomial.X 1 +
        MvPolynomial.C (65/128 : K) * MvPolynomial.X 2)} := by
  let z : K := -1/2
  have ha : 0 < ‖algebraMap K ℂ z‖ := by norm_num [z,map_ofNat,norm_div,Complex.norm_ofNat]
  have hz : ‖algebraMap K ℂ z‖ < 1 := by norm_num [z,map_ofNat,norm_div,Complex.norm_ofNat]
  apply ideal _ _ _ _ _ _ _ (coordinates j z hK hU hL ha hz f hf)
  have e := two f hf z hz
  rw [show rest z = -4625/9954 by norm_num [rest,z,a,b],
    show first z = -4455/6241 by norm_num [first,z,a],
    show last z = 65/128 by norm_num [last,z,b],
    show middle z = 0 by norm_num [middle,z,a,b],map_zero,zero_mul,add_zero] at e
  exact e
end II178
