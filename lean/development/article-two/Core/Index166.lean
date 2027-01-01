import Core.Def166
noncomputable section
namespace II166
open II106 II150 II151 II153 II154 II157
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N} {T : Tags N G} {d : Pair l j T J}
open II159

abbrev Base (g : Grid t j u M J) (d : Pair l j T J) :=
  (Σ b : activeBlocks u, g.Sites b) × Fin d.Q.natDegree
abbrev Axis (d : Pair l j T J) := Fin d.P.natDegree × Fin (J+1)

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)

private def arrange : Base g d × Axis d ≃ g.Slot :=
  have V (z : Σ i, G i) : g.par.v z + 1 = d.P.natDegree := by rw [gp,a.V]
  have W (z : Σ i, G i) : g.par.w z + 1 = d.Q.natDegree := by rw [gp,a.W]
  { toFun := fun p => ⟨p.1.1.1,p.1.1.2,p.2.2,Fin.cast (V _).symm p.2.1,Fin.cast (W _).symm p.1.2⟩
    invFun := fun z => ((⟨z.1,z.2.1⟩,Fin.cast (W _) z.2.2.2.2),Fin.cast (V _) z.2.2.2.1,z.2.2.1)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def slot : Base g d × Axis d ≃ Fin g.columns.count := (arrange g a gp).trans g.enum.symm

variable (p : Base g d × Axis d)

private theorem enum_slot : g.enum (slot g a gp p) = arrange g a gp p :=
  g.enum.apply_symm_apply _

@[simp] theorem slot_block : g.columns.block (slot g a gp p) = p.1.1.1.val := by
  exact congrArg (fun z : g.Slot => z.1.val) (enum_slot g a gp p)

@[simp] theorem slot_site : g.columns.site (slot g a gp p) = p.1.1.2.val := by
  exact congrArg (fun z : g.Slot => z.2.1.val) (enum_slot g a gp p)

@[simp] theorem slot_order : g.columns.order (slot g a gp p) = p.2.2.val := by
  exact congrArg (fun z : g.Slot => z.2.2.1.val) (enum_slot g a gp p)

@[simp] theorem slot_pos : II159.pos g a gp (slot g a gp p) = (p.2.1,p.1.2) := by
  exact Prod.ext (Fin.ext (congrArg (fun z : g.Slot => z.2.2.2.1.val) (enum_slot g a gp p)))
    (Fin.ext (congrArg (fun z : g.Slot => z.2.2.2.2.val) (enum_slot g a gp p)))

omit [CharZero K] in
private theorem eqSlot (r s : g.Slot) (hb : r.1.val = s.1.val) (hm : r.2.1.val = s.2.1.val)
    (ho : r.2.2.1.val = s.2.2.1.val) (hv : r.2.2.2.1.val = s.2.2.2.1.val)
    (hw : r.2.2.2.2.val = s.2.2.2.2.val) : r = s := by
  rcases r with ⟨r,m,v,b,c⟩
  rcases s with ⟨s,n,w,d,e⟩
  have E : r = s := Subtype.ext hb
  subst s
  have E : m = n := Subtype.ext hm
  have X : v = w := Fin.ext ho
  have Y : b = d := Fin.ext hv
  have Z : c = e := Fin.ext hw
  rw [E,X,Y,Z]

theorem slot_wire (e : Inputs d g (slot g a gp p)) (h : e.1.val = 1 ∨ e.1.val = l)
    (hJ : e.2.2.2.val < J+1) :
    wire g a gp (slot g a gp p) e =
    slot g a gp ((p.1.1,e.2.1.2),e.2.1.1,⟨e.2.2.2.val,hJ⟩) := by
  let i := slot g a gp p
  let k := wire g a gp i e
  have H : (if e.1.val = 1 ∨ e.1.val = l then 0 else 1) < g.columns.len i := by
    rw [ite_eq_left h]
    exact len_pos (g.enum i).2.1
  have E : g.columns.block k = g.columns.block i ∧ g.columns.site k = g.columns.site i ∧
      g.columns.order k = e.2.2.2.val ∧ g.columns.vpos k = e.2.1.1.val ∧
      g.columns.wpos k = e.2.1.2.val := by
    unfold k wire
    rw [dite_eq_left H]
    obtain ⟨hb,hm,ho,hv,hw,_⟩ := Classical.choose_spec (locate g a gp i e.1 e.2.1 _ (earlier e) H)
    exact ⟨hb,hm.trans (by rw [ite_eq_left h,one_mul]),ho,hv,hw⟩
  obtain ⟨hb,hm,ho,hv,hw⟩ := E
  apply g.enum.injective
  rw [enum_slot g a gp ((p.1.1,e.2.1.2),e.2.1.1,⟨e.2.2.2.val,hJ⟩)]
  apply eqSlot
  · exact hb.trans (slot_block g a gp p)
  · exact hm.trans (slot_site g a gp p)
  · exact ho
  · exact hv
  · exact hw

end II166
