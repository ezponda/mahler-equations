import Core.Lift162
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
include rep in
theorem truncAct (x : Fin g.columns.dim → E C) (i : Fin g.columns.count) :
    WittVector.truncate (g.columns.len i) (vec g.columns (act (II155.rf C) r x) i) =
    WittVector.truncate (g.columns.len i)
      ((circuit g a gp i).run (coeffLift l j C) x) := by
  apply TruncatedWittVector.ext
  intro n
  let k := g.columns.index.symm ⟨i,n⟩
  have H := rep k
  unfold k at H
  rw [Equiv.apply_symm_apply] at H
  rw [WittVector.coeff_truncate,WittVector.coeff_truncate,vec,WittVector.coeff_mk,
    dite_eq_left n.isLt]
  exact realized _ _ _ _ (r.good k) H x

omit [CharZero K] in
theorem mapAct {m : ℕ} (r : LocalRows C m) (x : Fin m → O C) :
    inc C ∘ act (II155.i C) r x = act (II155.rf C) r (inc C ∘ x) := by
  funext k
  simp only [Function.comp_apply,act,map_eval₂Hom]
  rw [show (inc C).comp (II155.i C) = II155.rf C from RingHom.ext (inc_base C)]
  rfl

theorem phiAct {m : ℕ} (r : LocalRows C m) (x : Fin m → O C) :
    phi w.world (r.sys 0) x = act (II155.i C) r x := by
  rw [r.same]
  funext k
  have E (P : TestPoly C m) :
      eval₂Hom (II155.i C) x (rationalize P) =
      eval₂Hom w.world.c (fun u => u.elim w.world.x x) P := by
    induction P using MvPolynomial.induction_on with
    | C z => simp [rationalize]; rfl
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i ih =>
      rw [map_mul,map_mul,ih,map_mul]
      cases i <;> simp [rationalize]
      exact Or.inl rfl
  have D (p : Polynomial C) :
      II155.i C (algebraMap (Polynomial C) (RatFunc C) p) = p.eval₂ w.world.c w.world.x := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,Polynomial.eval₂_add,hp,hq]
    | monomial n z =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
        Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X]
      rfl
  rw [LocalRows.value,act,LocalRows.coords,map_mul,eval₂Hom_C,map_inv₀,D,E,div_eq_mul_inv,mul_comm]

variable [CharP C l]
include rep in
theorem fixed (co : Coherent w.a.pos a) :
    act (II155.rf C) r (w.a.τ ∘ point g.columns w.world) = point g.columns w.world := by
  funext k
  let i := (g.columns.index k).1
  let n := (g.columns.index k).2
  let y (k : Fin g.columns.dim) := PowerSeries.expand q (by have := w.a.pos; omega)
    (reduced C g.columns k)
  have E := congrArg (TruncatedWittVector.coeff n)
    (execute g a gp i C w.a.pos co)
  rw [WittVector.coeff_truncate,WittVector.coeff_truncate] at E
  have H := congrArg (ps C) E.symm
  rw [← WittVector.map_coeff,natural] at H
  have e : w.a.τ ∘ point g.columns w.world = ps C ∘ y := by
    funext b
    exact w.a.series _
  rw [e,act,LocalRows.coords,realized _ _ _ _ (r.good k) (rep k)]
  exact H
