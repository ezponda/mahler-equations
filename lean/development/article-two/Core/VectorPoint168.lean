import Core.Anchor168
import Core.Transfer168
import Core.Twist168
noncomputable section
namespace II168
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II164 II166 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

def mat (d : Pair l j T J) (w : Setup C q) := Matrix.of (II166.U d w)

include rep in
theorem aligned (y : Fin g.columns.count → O C) :
    bottom g r w y ∘ anchor g a gp =
      bundle l (Wt g w t.A) (Wt g w t.B) (Wt g w t.D) (mat d w)
        (w.σ ∘ (y ∘ anchor g a gp)) := by
  funext z
  have E := zeroRow g a gp r rep w y _ (anchor_order g a gp z)
  have he : II159.pos g a gp (anchor g a gp z) = (z.1.2,z.2) := slot_pos g a gp _
  have hb : g.columns.block (anchor g a gp z) = bs g z.1.1 := slot_block g a gp _
  have hs : g.columns.site (anchor g a gp z) = ms g z.1.1 := slot_site g a gp _
  dsimp only at E
  rw [hb,hs] at E
  simp only [anchor_sib] at E
  unfold bundle
  split at E
  · rename_i h
    have H : 0 < z.2.val := by rw [he] at h; exact h
    rw [dite_eq_left H]
    have V : (⟨(II159.pos g a gp (anchor g a gp z)).2.val - 1,by omega⟩ : Fin d.Q.natDegree) =
        ⟨z.2.val - 1,by omega⟩ := Fin.ext (by simp [he])
    rw [V,he] at E
    exact E
  · rename_i h
    rw [he] at h E
    rw [dite_eq_right h]
    exact E

def scalarPoly (z : Plane g d) : MvPolynomial (Fin g.columns.count) (O C) :=
  MvPolynomial.C (origin g w z) +
   (MvPolynomial.C (Wt g w t.A z.1.1) * X (anchor g a gp z) +
    MvPolynomial.C (Wt g w t.B z.1.1) *
      (∑ k, MvPolynomial.C (mat d w z.1.2 k) * X (row g a gp z k)^l) +
    if h : 0 < z.2.val then MvPolynomial.C (Wt g w t.D z.1.1) *
      X (anchor g a gp (z.1,⟨z.2.val-1,by omega⟩)) else 0)

omit [CharP C l] in
theorem scalarEval {F : Type} [Field F] (ι : O C →+* F) (x : Fin g.columns.count → F)
    (z : Plane g d) :
    eval₂Hom ι x (scalarPoly g a gp w z) = ι (origin g w z) +
      bundle l (ι ∘ Wt g w t.A) (ι ∘ Wt g w t.B) (ι ∘ Wt g w t.D)
        ((mat d w).map ι) (x ∘ anchor g a gp) z := by
  unfold scalarPoly bundle
  split <;> simp [Matrix.map_apply,row]

def baseX := project g (point g.columns w.world) ∘ anchor g a gp

include rep in
theorem vectorPoint (co : Coherent w.a.pos a) :
    baseX g a gp w = w.world.inc ∘ (origin (d:=d) g w) +
      bundle l (w.world.inc ∘ Wt g w t.A) (w.world.inc ∘ Wt g w t.B) (w.world.inc ∘ Wt g w t.D)
        ((mat d w).map w.world.inc) (w.a.τ ∘ baseX g a gp w) := by
  funext z
  have E := transfer g a gp r rep w co (anchor g a gp z) (scalarPoly g a gp w z)
  refine (E ?_).trans (scalarEval g a gp w w.world.inc _ z)
  intro y
  let u := w.σ.symm ∘ y
  have h : w.world.σ ∘ seed g u = seed g y := by
    funext k
    exact w.σ.apply_symm_apply _
  have H := congrFun (aligned g a gp r rep w u) z
  unfold bottom at H
  rw [h,Function.comp_apply,Pi.sub_apply,origin_eq g a gp r rep w,sub_eq_iff_eq_add',show
      w.σ ∘ (u ∘ anchor g a gp) = y ∘ anchor g a gp from funext fun _ => w.σ.apply_symm_apply _] at H
  exact H.trans (scalarEval g a gp w (RingHom.id _) y z).symm
end II168
