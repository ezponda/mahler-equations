import Core.Return166
noncomputable section
namespace II168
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
open II164 PowerSeries
attribute [local instance] II118.psZero

theorem projectSeries (w : Setup C q) [CharP C l] (i : Fin g.columns.count) :
    project g (point g.columns w.world) i =
    w.world.ps (PowerSeries.map (redCoeffs l j C) (argument g.columns i)) := by
  let D (z : Σ k, Fin (g.columns.len k)) :=
    (II118.lift l (II118.expandRing _ l hp.out.ne_zero)
      (II118.seriesLift l (II119.residue l j) (fun u => (II119.ker l j u).mp)
        ZMod.pow_card) (argument g.columns z.1)).coeff z.2.val
  let z : Σ k, Fin (g.columns.len k) := ⟨i,⟨0,(g.layout i).2.1⟩⟩
  have E : D z = argument g.columns i := by
    have H := II119.actualGhost l j (argument g.columns i) 0
    rw [II118.formula] at H
    simpa [II118.lowerSum,D,z] using H
  change w.world.ps (PowerSeries.map (redCoeffs l j C)
    (D (g.columns.index (g.columns.index.symm z)))) = _
  rw [Equiv.apply_symm_apply,E]

include gp in
theorem positive (w : Setup C q) [CharP C l] (co : Coherent w.a.pos a)
    (i : Fin g.columns.count) (hi : g.columns.order i = 0) :
    ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧
      II164.project g (II150.point g.columns w.world) i = w.world.ps y := by
  refine ⟨_,?_,projectSeries g w i⟩
  have H := (co (g.columns.block i)).1 (II159.pos g a gp i)
  have rawEq : g.columns.raw = a.par.raw := congrArg (fun p : Parameters l j G => p.raw) gp
  rw [PowerSeries.coeff_map]
  simp only [argument,rawEq,hi,coeff_expand,Nat.zero_div,coeff_mk,Nat.choose_zero_right,
    Nat.cast_one,one_mul]
  simpa [II159.pos] using congrArg (redCoeffs l j C) H

end II168
