import CandidateII.Mixed.JointFull
import CandidateII.Mixed.JointLevels
import CandidateII.Mixed.ConstActual
import Core.Local209

/-!
# Lemma `mixed:gluing` (Article II, Lemma 5.11) at the actual tuples

`joint_actual_scalar`: the scalar coordinates of an actual variable rectangle and all reduced Witt
coordinates of the divided differences at all constant sites are algebraically independent.
`joint_actual_generic`: all reduced Witt coordinates of the variable rectangle, derivatives included,
and of the constant sites are algebraically independent over `Ω`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II108 II150 II151 II153 II155 II156 II161 II164 II166 II154 II159 II162 II157
open II168 II169 Finset MvPolynomial
open scoped Classical

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
variable {T : Tags N G} {d : Pair l j T J} {𝕜 : Type} [Field 𝕜] [Algebra (ZMod l) 𝕜]
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows 𝕜 g.columns.dim) (rep : Represents g a gp r)
variable [CharP 𝕜 l] [IsAlgClosed 𝕜] [Algebra.IsAlgebraic (ZMod l) 𝕜]
variable (w : Setup 𝕜 q) {r' : ℕ} (hq : 2 ≤ q) (Es : Fin r' → ConstEq l q)

include rep in
theorem joint_actual_scalar (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (co : Coherent w.a.pos a) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (fun k : II150.Scalar g.columns => point g.columns w.world k.val)
        (fun k : CKey (CSite l q) r' => (constTuple j hq Es w k.1).coeff k.2))) := by
  have : CharP (O 𝕜) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast w.world.c, CharP.cast_eq_zero, map_zero])
  have test := II209.reverseTests t w loc cop
  refine joint_scalar_generic g a gp r rep (constTuple j hq Es w) (thetaW w)
    (S := actualWeights j Es 𝕜) loc cop test co ?_ (fun m : CSite l q => m.val) Subtype.val_injective (fun m => m.2.2.1)
    (fun m => ?_) (thetaW_zero w) (fun k => PowerSeries.map (resC j 𝕜)
      (PowerSeries.expand k.1.val k.1.2.1 (Ser j hq Es k.2))) (fun k => wittRed_zero j w _)
    (constTuple_eq j hq Es w)
  · intro h
    have := (CharP.cast_eq_zero_iff 𝕜 l q).mp h
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd this dvd_rfl))
  · exact fun h => m.2.2.2 ((CharP.cast_eq_zero_iff 𝕜 l _).mp h)

include rep in
/-- **Article II, Lemma 5.11 (`mixed:gluing`).** `g` is a completed rectangle of the variable blocks
with its parameter model `a` and the rows `r` of its reduced map, `Es` a list of constant equations.
Under (K1)--(K3) (`Local21`) all reduced Witt coordinates of the variable blocks (`II150.point`,
all argument and parameter derivatives) and of the constant sites (`constTuple`, all sites `m` with
`q, ℓ ∤ m`, all levels) are algebraically independent over `Ω`. -/
theorem joint_actual_generic (loc : Local21 t w.world) (cop : Nat.Coprime q l)
    (co : Coherent w.a.pos a) :
    Function.Injective (eval₂Hom (inc 𝕜)
      (Sum.elim (point g.columns w.world)
        (fun k : CKey (CSite l q) r' => (constTuple j hq Es w k.1).coeff k.2))) := by
  have : CharP (O 𝕜) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast w.world.c, CharP.cast_eq_zero, map_zero])
  exact joint_generic_of_scalar g a gp r rep w (actualWeights j Es 𝕜) (thetaW w)
    (constTuple j hq Es w) loc co cop (II209.reverseTests t w loc cop) (constTuple_eq j hq Es w)
    (joint_actual_scalar g a gp r rep w hq Es loc cop co)

end CandidateII.Mixed
