import Core.Split166
import Core.Blocks166
import Core.Actual166
noncomputable section
namespace II166
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II164 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

include rep in
theorem connect (x : Base g d × Axis d → O C) (b : Base g d)
    (low : ∀ a : Base g d, a.2.val < b.2.val → ∀ j, x (a,j) = 0) (z : Axis d) :
    bottom g r w (x ∘ (slot g a gp).symm) (slot g a gp (b,z)) =
      localMap t d w b.1.1.val.1 b.1.2.val (fun k => x (b,k)) z := by
  let i := slot g a gp (b,z)
  let c := (g.columns.block i).1
  let n := g.columns.order i
  let m := g.columns.site i
  let B := II159.pos g a gp i
  let Y (u : Rect d.P d.Q) (k : ℕ) :=
    if hk : k < J+1 then w.σ (x ((b.1,u.2),u.1,⟨k,hk⟩)) else 0
  have hn : n ≤ J := by
    unfold n i
    rw [slot_order]
    exact Nat.le_of_lt_succ z.2.isLt
  have hb : B = (z.1,b.2) := slot_pos g a gp (b,z)
  have hy : ∀ u : Rect d.P d.Q, u.2.val < B.2.val → ∀ k, Y u k = 0 := by
    rw [hb]
    intro u h k
    unfold Y
    split
    · rw [low (b.1,u.2) h,map_zero]
    · rfl
  have H := splitSum w t d c m n hn B Y
  rw [shortPortion w t d c m n B Y hy,farPortion] at H
  rw [bottomSum g a gp r rep w]
  refine Eq.trans ?_ (H.trans ?_)
  · apply sum_congr rfl
    intro e _
    by_cases h : e.1.val = 1 ∨ e.1.val = l
    · have hj : e.2.2.2.val < J+1 := Nat.lt_succ_of_le ((earlier e).trans hn)
      simp only [ite_eq_left h,slot_wire g a gp (b,z) e h hj,Function.comp_apply,
        Equiv.symm_apply_apply,Y,dite_eq_left hj]
      rfl
    · rw [ite_eq_right h,ite_eq_right h]
  · unfold localMap vectorMap
    rw [sum_add_distrib]
    simp only [c,n,m,i,hb,slot_block,slot_site,slot_order,Y,dite_eq_left (Fin.isLt _),
      Matrix.of_apply]

set_option maxHeartbeats 1000000 in
theorem reindex {X Y Ω : Type} [Field Ω] [Infinite Ω] (e : X ≃ Y) (F : (Y → Ω) → Y → Ω)
    (den : KDense (fun x => F (x ∘ e.symm) ∘ e)) : KDense F := by
  intro P van
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  let f (x : X → Ω) := F (x ∘ e.symm) ∘ e
  have E (x) (n : ℕ) : F^[n] (x ∘ e.symm) = (f^[n] x) ∘ e.symm := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      ext i
      simp [f]
  have H := den.pull (fun x => x ∘ e.symm)
    (fun i => ⟨MvPolynomial.X (e.symm i),fun x => by simp⟩) P
    (by
      rintro x ⟨n,hn,h⟩
      apply van
      exact ⟨n,hn,by rw [E,show f^[n] x = 0 from h]; rfl⟩)
    (y ∘ e)
  simpa [Function.comp_def] using H

variable [CharP (O C) l] [IsAlgClosed C]
include rep in
theorem firstLevel (loc : Local21 t w.world) (cop : Nat.Coprime q l) :
    II150.dense {y | ∃ n : ℕ, 0 < n ∧ (bottom g r w)^[n] y = 0} := by
  apply reindex (slot g a gp) (bottom g r w)
  let F : (Base g d × Axis d → O C) →+ (Base g d × Axis d → O C) :=
    AddMonoidHom.mk' (fun x => bottom g r w (x ∘ (slot g a gp).symm) ∘ slot g a gp) (by
      intro x y
      rw [show (x+y) ∘ (slot g a gp).symm = x ∘ (slot g a gp).symm + y ∘ (slot g a gp).symm
          from rfl,bottomAdd g a gp r rep w]
      rfl)
  let D (b : Base g d) : (Axis d → O C) →+ (Axis d → O C) :=
    AddMonoidHom.mk' (localMap t d w b.1.1.val.1 b.1.2.val)
      (localAdd t d w b.1.1.val.1 b.1.2.val)
  have H (b : Base g d) := actual t d w b.1.1.val.1 b.1.2.val loc cop
    (g.validSite b.1.1 b.1.2)
  exact blocks F D (fun b => b.2.val) (fun b x low => connect g a gp r rep w x b low)
    (fun b => (H b).2) (fun b => (H b).1)
end II166
