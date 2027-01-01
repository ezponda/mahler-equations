import Core.Return162
import Core.Layers164
noncomputable section
namespace II164
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

abbrev advance (s : Columns l j G) (r : LocalRows C s.dim) (w : Setup C q) :=
  II150.step s w.world (r.sys 0)

def pack {A : Type} [CommRing A] (s : Columns l j G) (z : Fin s.dim → A) (b : Fin s.count) :=
  WittVector.truncate (s.len b) (vec s z b)

omit [CharZero K] in
theorem pack_add {A : Type} [CommRing A] (s : Columns l j G) (z y : Fin s.dim → A)
    (b : Fin s.count) : pack s (plus s z y) b = pack s z b + pack s y b := by
  unfold pack
  rw [← map_add]
  exact truncCoords s (vec s z + vec s y) b

omit [CharZero K] in
theorem pack_coeff {A : Type} [CommRing A] (s : Columns l j G)
    (z : Fin s.dim → A) (k : Fin s.dim) :
    TruncatedWittVector.coeff (s.index k).2 (pack s z (s.index k).1) = z k := by
  rw [pack,WittVector.coeff_truncate,vec,WittVector.coeff_mk,dite_eq_left (s.index k).2.isLt]
  exact congrArg z (s.index.symm_apply_apply k)

omit [CharZero K] [CharP C l] [Algebra (ZMod l) C] in
theorem pack_step (k : Fin g.columns.dim → O C) (i : Fin g.columns.count) :
    pack g.columns (inc C ∘ advance g.columns r w k) i =
    pack g.columns (act (II155.rf C) r (inc C ∘ (w.world.σ ∘ k))) i -
    pack g.columns (act (II155.rf C) r 0) i := by
  let s := g.columns
  let y := inc C ∘ (w.world.σ ∘ k)
  let A := act (II155.rf C) r
  have H : inc C ∘ advance s r w k = coords s (vec s (A y) - vec s (A 0)) := by
    funext b
    simp only [Function.comp_apply,advance,II150.step,phiAct,← WittVector.map_coeff,map_sub,vecMap,
      mapAct,coords,Pi.sub_apply]
    have eq : inc C ∘ (0 : Fin s.dim → O C) = 0 := by ext; simp
    rw [eq]
  rw [H,pack,truncCoords,Pi.sub_apply,map_sub]
  rfl

include rep in
theorem advance_add (x y : Fin g.columns.dim → O C) :
    advance g.columns r w (plus g.columns x y) =
      plus g.columns (advance g.columns r w x) (advance g.columns r w y) := by
  let s := g.columns
  let h := (inc C).comp w.σ.toRingHom
  let A := act (II155.rf C) r
  let : CharP (II155.E C) l := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (w.world.inc.comp w.world.c),CharP.cast_eq_zero,map_zero])
  funext k
  apply (inc C).injective
  change (inc C ∘ advance s r w (plus s x y)) k = _
  rw [plusMap,← pack_coeff s (inc C ∘ _) k,← pack_coeff s (plus s _ _) k]
  congr 1
  rw [pack_add,pack_step,pack_step,pack_step]
  have e : inc C ∘ (w.world.σ ∘ plus s x y) = plus s (h ∘ x) (h ∘ y) :=
    funext fun _ => plusMap s h x y _
  rw [e]
  have T := runPlus (circuit g a gp (s.index k).1) (ready g a gp w.a.pos _)
    (coeffLift l j C) (h ∘ x) (h ∘ y)
  rw [← truncAct g a gp r rep,← truncAct g a gp r rep,← truncAct g a gp r rep,
    ← truncAct g a gp r rep] at T
  rw [sub_add_sub_comm,sub_eq_iff_eq_add]
  rw [show ∀ x y : TruncatedWittVector l (s.len (s.index k).1) (E C),
    x - (y+y) + y = x-y by intros; abel]; exact eq_sub_of_add_eq T

omit [CharP C l] [CharZero K] [Algebra (ZMod l) C] in
theorem advance_zero : advance g.columns r w 0 = 0 := by
  funext k
  simp [advance,II150.step,show w.world.σ ∘ (0 : Fin g.columns.dim → O C) = 0 by ext; simp]


include rep in
theorem kernel_add (x : Fin g.columns.dim → O C)
    (hx : x ∈ kernels g.columns w.world (r.sys 0)) (y : Fin g.columns.dim → O C)
    (hy : y ∈ kernels g.columns w.world (r.sys 0)) :
    plus g.columns x y ∈ kernels g.columns w.world (r.sys 0) := by
  obtain ⟨m,hm,ex⟩ := hx
  obtain ⟨n,hn,ey⟩ := hy
  let f := advance g.columns r w
  have z : ∀ t : ℕ, f^[t] 0 = 0 := Function.iterate_fixed (advance_zero g r w)
  have add : ∀ t : ℕ, f^[t] (plus g.columns x y) =
      plus g.columns (f^[t] x) (f^[t] y) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [Function.iterate_succ_apply', ih, show ∀ x y, f (plus g.columns x y) =
        plus g.columns (f x) (f y) from advance_add g a gp r rep w]
  change f^[m] x = 0 at ex
  change f^[n] y = 0 at ey
  refine ⟨m+n,by omega,add _ |>.trans ?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply,ey,z,
    ← Function.iterate_add_apply, Nat.add_comm m n,Function.iterate_add_apply,ex,z]
  funext k
  exact congrFun (II162.plus_zero (s := g.columns) (0 : Fin g.columns.dim → O C)) k

end II164
