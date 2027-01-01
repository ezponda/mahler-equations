import Core.Vector166
import Core.Entry166
import Core.Index166
noncomputable section
namespace II166
open II106 II150 II154 II155 II159
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {T : Tags N G} {C : Type} [Field C] [Algebra (ZMod l) C]
    (t : Data l q I G) (d : Pair l j T J) (w : Setup C q) (c : I) (m : ℕ)

def localMap := vectorMap l w.σ (coef q (atOrder w m (t.A c)))
  (coef (q*l) (atOrder w m (t.B c))) (Matrix.of (U d w)) J

variable [CharP (O C) l]
theorem localAdd (x y : Axis d → O C) :
    localMap t d w c m (x+y) = localMap t d w c m x + localMap t d w c m y := by
  funext z
  simp only [localMap,vectorMap,Pi.add_apply,map_add,add_pow_char,mul_add,Finset.sum_add_distrib]
  ring

variable [CharP C l] [IsAlgClosed C]
theorem actual (h : Local21 t w.world) (cop : Nat.Coprime q l) (hm : valid l q m) :
    KDense (localMap t d w c m) ∧ Function.Surjective (localMap t d w c m) := by
  have sh : Shape w.world c m t (coef q (atOrder w m (t.A c)))
      (coef (q*l) (atOrder w m (t.B c))) := by
    apply shape w.world c m h cop hm <;> simp only [atOrder,partStart,partSlope,weightAt]
  obtain ⟨η,_,inv,tw⟩ := II164.moore (l:=l) d.P d.p d.p0 d.unit (redCoeffs l j C)
  let M := Matrix.of fun a b : Fin d.P.natDegree => w.world.c (η a ^ (l^b.val))
  have inv' : IsUnit M := inv.map w.world.c.mapMatrix
  have tw' (a b) : ∑ r, M a r * Matrix.of (U d w) r b = (M a b)^l := by
    simpa only [M,U,Matrix.of_apply,map_sum,map_mul,map_pow] using congrArg w.world.c (tw a b)
  exact vector w.world c m h cop hm sh J M (Matrix.of (U d w)) inv' tw'
    (fun _ _ => w.world.fix _)
end II166
