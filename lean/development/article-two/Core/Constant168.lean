import Core.Return166
noncomputable section
namespace II168
open II164 PowerSeries II154.Raw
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

attribute [local instance] II118.psZero
variable [CharP C l] (w : Setup C q)
open II107

private theorem seedVal (j : K →+* L) (t : Data l q I G) (i : I) (b : G i)
    (n : ℕ) (hn : 0 < n) :
    (coeffLift l j C (PowerSeries.expand n hn.ne'
      (liftSeries _ (input t K i b) (integralInput j t i b)))).coeff 0 =
    w.world.inc (weightAt w.world n (t.p i b) /
      (1 - (w.world.x^n)^(t.a i b))^(t.b i b)) := by
  let S := II119.base l j
  let D : Polynomial S := (1-Polynomial.X^(t.a i b))^(t.b i b)
  let F := liftSeries _ (input t K i b) (integralInput j t i b)
  let A := II161.lift j (t.p i b) (((t.ok i).2.2.2.2 b).1)
  have he : D.toPowerSeries * F = A.toPowerSeries := by
    apply PowerSeries.map_injective S.subtype Subtype.val_injective
    unfold F A
    rw [map_mul,liftMap,II161.lift_spec]
    have ed : PowerSeries.map S.subtype D.toPowerSeries =
        (liftP K ((1-Polynomial.X^(t.a i b))^(t.b i b))).toPowerSeries := by
      simp [D,liftP]
    rw [ed]
    have nz : PowerSeries.constantCoeff
        (liftP K ((1-Polynomial.X^(t.a i b))^(t.b i b))).toPowerSeries ≠ 0 :=
      (II107.denom t i b).trans_ne one_ne_zero
    rw [input,← mul_assoc,PowerSeries.mul_inv_cancel _ nz,one_mul]
  let f := w.world.ps.comp ((II118.expandRing C n hn.ne').comp (PowerSeries.map (redCoeffs l j C)))
  have ef (P : Polynomial S) :
      f P.toPowerSeries = w.world.inc ((P.map (redCoeffs l j C)).eval₂ w.world.c (w.world.x^n)) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.map_add,Polynomial.eval₂_add,Polynomial.coe_add,map_add] at *
      rw [hp,hq]
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [f,II118.expandRing,Polynomial.eval₂_mul,PowerSeries.expand_C,w.world.atX,w.world.atC]
  have en : (1 - (w.world.x^n)^(t.a i b))^(t.b i b) ≠ 0 := by
    apply pow_ne_zero
    intro hz
    have H := w.world.transcendental (1-(Polynomial.X^n)^(t.a i b)) (by simp [Polynomial.eval₂_pow,hz])
    have ha := ((t.ok i).2.2.2.2 b).2.2.1
    have hh := congrArg (Polynomial.eval (0:C)) H
    simp [ha.ne',hn.ne'] at hh
  have H := congrArg f he
  rw [map_mul,ef,ef] at H
  simp only [A,II161.maps,D,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,
    Polynomial.map_X,Polynomial.eval₂_pow,Polynomial.eval₂_sub,Polynomial.eval₂_one,
    Polynomial.eval₂_X] at H
  have e := II118.seriesGhost l (residue l j) (fun u => (II119.ker l j u).mp)
    ZMod.pow_card F 0
  simp [II118.formula,II118.lowerSum] at e
  change (coeffLift l j C (PowerSeries.expand n hn.ne' F)).coeff 0 = _
  rw [coeffLift,RingHom.comp_apply,WittVector.map_coeff,redExpand]
  simp only [redLift,WittVector.map_coeff,RingHom.comp_apply]
  rw [e]
  change f F = _
  rw [map_div₀,eq_div_iff (by exact (map_ne_zero_iff _ w.world.inc.injective).mpr en),mul_comm]
  exact H

theorem constant (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) (i : Fin g.columns.count) (hi : g.columns.order i = 0) :
    II164.project g (II162.act (II155.i C) r 0) i =
    if (II159.pos g a gp i).1.val = 0 ∧ (II159.pos g a gp i).2.val = 0 then
      weightAt w.world (g.columns.site i) (t.p (g.columns.block i).1 (g.columns.block i).2) /
      (1 - (w.world.x^g.columns.site i)^(t.a (g.columns.block i).1 (g.columns.block i).2))^
        (t.b (g.columns.block i).1 (g.columns.block i).2)
    else 0 := by
  let k := g.columns.index.symm ⟨i,⟨0,(g.layout i).2.1⟩⟩
  apply (II155.inc C).injective
  change (II155.inc C ∘ act (II155.i C) r 0) k = _
  rw [mapAct,show II155.inc C ∘ (0 : Fin g.columns.dim → O C) = 0 by ext; simp]
  have H := congrArg (TruncatedWittVector.coeff ⟨0,(g.layout i).2.1⟩)
    (truncAct g a gp r rep 0 i)
  rw [WittVector.coeff_truncate,WittVector.coeff_truncate,vec,WittVector.coeff_mk,
    dite_eq_left (g.layout i).2.1] at H
  refine H.trans ?_
  have vz (b : Fin g.columns.count) :
      vec g.columns (0 : Fin g.columns.dim → E C) b = 0 := by
    ext n; simp [vec]
  simp only [Row.run,vz,map_zero,ite_self,mul_zero,Finset.sum_const_zero,add_zero]
  change (coeffLift l j C (PowerSeries.expand _ (g.columns.pos i).ne'
    (II159.diff (g.columns.order i) (src j d.P d.Q t (g.columns.block i).1
      (g.columns.block i).2 (II159.pos g a gp i))))).coeff 0 = _
  rw [hi,II159.diff_zero,src,seedAt]
  split
  · exact seedVal w j t _ _ _ (g.columns.pos i)
  · simp
end II168
