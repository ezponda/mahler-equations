import Core.Return166
noncomputable section
namespace II168
open II164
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

theorem transfer [CharP C l] (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) (co : Coherent w.a.pos a) (i : Fin g.columns.count)
    (P : MvPolynomial (Fin g.columns.count) (O C))
    (h : ∀ y, II164.project g (II162.act (II155.i C) r (II164.seed g y)) i = MvPolynomial.eval y P) :
    II164.project g (point g.columns w.world) i =
      MvPolynomial.eval₂Hom w.world.inc (w.a.τ ∘ II164.project g (point g.columns w.world)) P := by
  let k (i : Fin g.columns.count) := g.columns.index.symm ⟨i,⟨0,(g.layout i).2.1⟩⟩
  have E : MvPolynomial.map (II155.i C) (r.coords (k i)) = rename k P := by
    apply MvPolynomial.funext
    intro x
    rw [eval_map,eval_rename]
    change act (II155.i C) r x (k i) = eval (project g x) P
    rw [← h]
    let y := seed g (project g x)
    have hy : project g x = project g y := by
      funext b
      change project g x b = seed g (project g x) (g.columns.index.symm ⟨b,⟨0,(g.layout b).2.1⟩⟩)
      rw [seed,Equiv.apply_symm_apply]
    have em : II164.masked g.columns i 0 x = II164.masked g.columns i 0 y := by
      apply masked_eq
      intro b hb
      exact project_eq g x y hy b (hb.resolve_left (by omega)).1
    have ev (b) : (vec g.columns x b).coeff 0 = (vec g.columns y b).coeff 0 := by
      simp only [vec,WittVector.coeff_mk,dite_eq_left (g.layout b).2.1]
      exact congrFun hy b
    have dx := II164.diagonal g a gp r rep i 0 (g.layout i).2.1 x
    have dy := II164.diagonal g a gp r rep i 0 (g.layout i).2.1 y
    simp only [em,ev] at dx
    exact sub_left_inj.mp (dx.trans dy.symm)
  let Y := w.a.τ ∘ point g.columns w.world
  have H := congrArg (eval₂ w.world.inc Y) E
  rw [eval₂_map,eval₂_rename,show w.world.inc.comp (II155.i C) = II155.rf C from
    RingHom.ext (inc_base C)] at H
  refine Eq.trans ?_ H
  exact congrFun (fixed g a gp r rep w co).symm (k i)
end II168
