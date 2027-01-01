import Core.Restrict169
import Core.Translate169
import Core.Advance169
noncomputable section
namespace II169
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II164 II166 II168 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

variable {w : Setup C q} (f : Frame d w)
    (k : Key g) (hk : g.columns.order (col g.columns k) = 0)
    {D : Type} (e : D → Key g) (inj : Function.Injective e)
    (cov : ∀ i : II150.Scalar g.columns, ht g.columns i.val < ht g.columns k → ∃ j, e j = i.val)

include cov in
omit [CharP C l] in
theorem agree (x y : Key g → O C) (h : ∀ i, mix g a gp f x (e i) = mix g a gp f y (e i))
    (i : II150.Scalar g.columns) (hi : ht g.columns i.val < ht g.columns k) : x i.val = y i.val := by
  rw [← undo g a gp f x,← undo g a gp f y]
  unfold unmix changeV
  apply sum_congr rfl
  intro v _
  obtain ⟨j,hj⟩ := cov ⟨move g a gp i.val v,(order_move g a gp _ _).trans i.property⟩
    ((ht_move g a gp _ _).trans_lt hi)
  have H := h j
  rw [hj] at H
  exact congrArg (_ * ·) H

include hk inj cov in
omit [CharP C l] in
theorem shiftStep (h : GW g.columns (O C)) :
    ∃ P, ∀ x, Z g a gp f (x+h) k = Z g a gp f x k +
      eval₂Hom w.world.inc (Z g a gp f x ∘ e) P := by
  let L := lin g a gp f.B k
  let z := dec g.columns h
  let P := II162.trans g.columns z L - L
  have E (x) : eval x P = mix g a gp f (plus g.columns x z) k - mix g a gp f x k := by
    change eval₂Hom (RingHom.id _) x P = _
    unfold P L
    rw [map_sub,eval_trans,linEval,linEval]
    rfl
  have aux (x y) (H : ∀ i, mix g a gp f x (e i) = mix g a gp f y (e i)) : eval x P = eval y P := by
    rw [E,E]
    simp only [mix,changeV,← sum_sub_distrib,← mul_sub]
    apply sum_congr rfl
    intro v _
    congr 1
    let i := move g a gp k v
    have hi := (order_move g a gp k v).trans hk
    let Y (j : Key g) := if g.columns.order (col g.columns j) = 0 then y j else x j
    have A := plusSupport g.columns i hi y Y z z
      (fun j => (ite_eq_left j.property).symm) (fun _ => rfl)
    have B := plusDiff g.columns i x Y z z (by
      intro j hj
      rw [show lev g.columns i = _ from lev_move g a gp k v] at hj
      unfold Y
      split
      · next hj' => exact agree g a gp f k e cov x y H ⟨j,hj'⟩ (lowerHt _ _ _ hj)
      · rfl) (fun _ _ => rfl)
    rw [show Y i = y i from ite_eq_left hi,← A,sub_self,add_zero] at B
    change plus g.columns x z i - x i = plus g.columns y z i - y i
    linear_combination B
  obtain ⟨Q,H⟩ := limit g a gp f e inj P aux
  refine ⟨Q,fun x => ?_⟩
  have R := H (shifted g w x)
  unfold P L at R
  rw [map_sub,eval_trans,linEval,linEval,← shifted_add] at R
  exact sub_eq_iff_eq_add'.mp R

variable [CharP (O C) l]
include hk inj cov rep in
theorem motionStep (co : Coherent w.a.pos a) :
    ∃ P, ∀ x, w.a.τ.symm (Z g a gp f (hom g a gp r rep w x) k) =
      w.world.inc (w.σ.symm (weight g w t.A k)) * Z g a gp f x k +
      w.world.inc (w.σ.symm (weight g w t.B k)) * (Z g a gp f x k)^l +
      eval₂Hom w.world.inc (Z g a gp f x ∘ e) P := by
  let L := lin g a gp f.B k
  let A := weight g w t.A k
  let B := weight g w t.B k
  let P := bind₁ (fun i => MvPolynomial.map (II155.i C) (r.coords i)) L -
    (MvPolynomial.C A * L + MvPolynomial.C B * L^l)
  have E (x) : eval x P = mix g a gp f (tail g r x) k := by
    change eval₂Hom (RingHom.id _) x P = _
    unfold P L
    simp only [map_sub,map_add,map_mul,map_pow,eval₂Hom_C,eval₂Hom_bind₁,eval₂Hom_map_hom,
      RingHom.id_comp,linEval]
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add'.mp (top g a gp r rep w f k hk x)))
  obtain ⟨Q,H⟩ := limit g a gp f e inj P (by
    intro x y h
    rw [E,E]
    exact tailEq g a gp r rep w f k hk x y (agree g a gp f k e cov x y h))
  refine ⟨MvPolynomial.map w.σ.symm.toRingHom Q,fun x => ?_⟩
  have comm (a) : w.a.τ (w.world.inc a) = w.world.inc (w.σ a) := (w.comm a).symm
  have back (Q : MvPolynomial D (O C)) (u : D → II155.E C) :
      w.a.τ (eval₂Hom w.world.inc u (MvPolynomial.map w.σ.symm.toRingHom Q)) =
        eval₂Hom w.world.inc (w.a.τ ∘ u) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [comm]
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp only [map_mul,hf,map_X,eval₂Hom_X',Function.comp_apply]
  have twist : blend g a gp f (w.a.τ ∘ shifted g w x) = w.a.τ ∘ Z g a gp f x := by
    funext j
    simp [Z,blend,changeV,map_sum,comm,f.fix]
  have acteq : act (II155.rf C) r (w.a.τ ∘ shifted g w x) =
      shifted g w (hom g a gp r rep w x) := by
    rw [show hom g a gp r rep w x = enc g.columns (advance g.columns r w (dec g.columns x)) from rfl]
    unfold shifted
    rw [dec_enc]
    exact translateAct g a gp r rep w co _
  have base : w.world.inc.comp (II155.i C) = II155.rf C :=
    RingHom.ext fun z => II155.inc_base C z
  have R := H (w.a.τ ∘ shifted g w x)
  unfold P L at R
  simp only [map_sub,map_add,map_mul,map_pow,eval₂Hom_C,eval₂Hom_bind₁,eval₂Hom_map_hom,
    base,linEval] at R
  change blend g a gp f (act (II155.rf C) r (w.a.τ ∘ shifted g w x)) k -
    (w.world.inc A * blend g a gp f (w.a.τ ∘ shifted g w x) k +
      w.world.inc B * (blend g a gp f (w.a.τ ∘ shifted g w x) k)^l) = _ at R
  rw [acteq,twist] at R
  apply w.a.τ.injective
  rw [RingEquiv.apply_symm_apply,map_add,back,map_add,map_mul,map_mul,map_pow,comm,comm,
    RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  exact sub_eq_iff_eq_add'.mp R
