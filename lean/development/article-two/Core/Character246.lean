import Core.Canon176
import Core.Assemble245
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
noncomputable section
namespace II246
open WittVector
variable {k : Type} [Field k] (l : ℕ) [hp : Fact l.Prime] [CharP k l]
theorem zero : CharZero (WittVector l k) := by
  rw [CharZero.charZero_iff_forall_prime_ne_zero]
  intro p h e
  have E := congrArg (WittVector.constantCoeff (p:=l) (R:=k)) e
  rw [map_natCast,map_zero,CharP.cast_eq_zero_iff k l] at E
  have v := (Nat.prime_dvd_prime_iff_eq hp.out h).mp E
  subst p
  have t := mul_charP_coeff_succ (p:=l) (1 : WittVector l k) 0
  simp [e] at t

variable [Algebra (ZMod l) k] [Algebra.IsAlgebraic (ZMod l) k]
include hp in
theorem torsion (x : kˣ) : 0 < orderOf x := by
  have h := II176.finiteOrbit (l:=l) x
  exact ((finite_powers (a:=x)).mp h).orderOf_pos
include hp in
theorem character : ∃ f : kˣ →* ℂ, Function.Injective f := by
  let : CharZero (WittVector l k) := zero l
  let A := FractionRing (WittVector l k)
  let r := algebraMap (WittVector l k) A
  let t := r.toMonoidHom.comp ((teichmuller l).comp (Units.coeHom k))
  have mem (x : kˣ) : t x ∈ algebraicClosure ℚ A := by
    apply mem_algebraicClosure_iff.mpr
    apply IsIntegral.isAlgebraic
    apply IsIntegral.of_pow (torsion l x)
    rw [← map_pow,pow_orderOf_eq_one,map_one]
    exact isIntegral_one
  let f : kˣ →* algebraicClosure ℚ A :=
    { toFun := fun x => ⟨t x,mem x⟩
      map_one' := Subtype.ext (map_one t)
      map_mul' := fun x y => Subtype.ext (map_mul t x y) }
  let g : algebraicClosure ℚ A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨g.toRingHom.toMonoidHom.comp f,g.injective.comp ?_⟩
  intro x y e
  have H : t x = t y := congrArg Subtype.val e
  have H' : teichmuller l (x:k) = teichmuller l (y:k) :=
    IsFractionRing.injective (WittVector l k) A H
  exact Units.ext (by simpa using congrArg (fun w => WittVector.coeff w 0) H')
end II246
