import Core.Action162
import Core.Shift162
noncomputable section
namespace II162
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II154 II159
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q)
variable [CharP C l]
include rep in
theorem translateAct (co : Coherent w.a.pos a) (k : Fin g.columns.dim → O C) :
    act (II155.rf C) r (w.a.τ ∘ plus g.columns (point g.columns w.world) (inc C ∘ k)) =
    plus g.columns (point g.columns w.world) (inc C ∘ II150.step g.columns w.world (r.sys 0) k) := by
  let s := g.columns
  let x := point g.columns w.world
  let y := inc C ∘ (w.world.σ ∘ k)
  let A := act (II155.rf C) r
  have E : w.a.τ ∘ plus s x (inc C ∘ k) = plus s (w.a.τ ∘ x) y := by
    funext b
    change w.a.τ.toRingHom _ = _
    rw [plusMap]
    have eq : w.a.τ.toRingHom ∘ (inc C ∘ k) = y := funext fun i => (w.comm (k i)).symm
    rw [eq]
    rfl
  have H : inc C ∘ II150.step s w.world (r.sys 0) k = coords s (vec s (A y) - vec s (A 0)) := by
    funext b
    simp only [Function.comp_apply,II150.step,phiAct,← WittVector.map_coeff,map_sub,vecMap,
      mapAct,coords,Pi.sub_apply]
    have eq : inc C ∘ (0 : Fin s.dim → O C) = 0 := by ext; simp
    rw [eq]
  rw [E,H]
  funext b
  let i := (s.index b).1
  let n := (s.index b).2
  let : CharP (II155.E C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (w.world.inc.comp w.world.c),CharP.cast_eq_zero,map_zero])
  have T := runPlus (circuit g a gp i) (ready g a gp w.a.pos i) (coeffLift l j C)
    (w.a.τ ∘ x) y
  rw [← truncAct g a gp r rep,← truncAct g a gp r rep,← truncAct g a gp r rep,
    ← truncAct g a gp r rep,fixed g a gp r rep w co] at T
  have B : WittVector.truncate (s.len i) (vec s (A (plus s (w.a.τ ∘ x) y)) i) =
      WittVector.truncate (s.len i) (vec s x i + vec s (coords s (vec s (A y) - vec s (A 0))) i) := by
    rw [map_add,truncCoords,Pi.sub_apply,map_sub,← add_sub_assoc]
    exact eq_sub_of_add_eq T
  have D := congrArg (TruncatedWittVector.coeff n) B
  rw [WittVector.coeff_truncate,WittVector.coeff_truncate] at D
  refine Eq.trans ?_ D
  rw [vec,WittVector.coeff_mk,dite_eq_left n.isLt]
  exact congrArg (A (plus s (w.a.τ ∘ x) y)) (s.index.symm_apply_apply b).symm
end II162
