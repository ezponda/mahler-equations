import Core.Main159
noncomputable section
namespace II161
open II106 II150 II151 II153 II154 II157
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N} {T : Tags N G} {d : Pair l j T J}
open II159
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (i : Fin g.columns.count)

def sibling (b : Rect d.P d.Q) : Fin g.columns.count :=
  have V (z : Σ i, G i) : g.par.v z + 1 = d.P.natDegree := by rw [gp,a.V]
  have W (z : Σ i, G i) : g.par.w z + 1 = d.Q.natDegree := by rw [gp,a.W]
  g.enum.symm ⟨(g.enum i).1,(g.enum i).2.1,(g.enum i).2.2.1,
    ⟨b.1.val,by rw [V]; exact b.1.isLt⟩,⟨b.2.val,by rw [W]; exact b.2.isLt⟩⟩

theorem sib_self : sibling g a gp i (II159.pos g a gp i) = i := by
  exact g.enum.symm_apply_apply i

theorem sib_fields (b : Rect d.P d.Q) :
    g.columns.block (sibling g a gp i b) = g.columns.block i ∧
    g.columns.site (sibling g a gp i b) = g.columns.site i ∧
    g.columns.order (sibling g a gp i b) = g.columns.order i ∧
    g.columns.len (sibling g a gp i b) = g.columns.len i ∧
    II159.pos g a gp (sibling g a gp i b) = b := by
  refine ⟨?_,?_,?_,?_,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
    simp only [II159.pos,Grid.columns,Grid.lengths,sibling] <;> rw [Equiv.apply_symm_apply]

omit [CharZero K] in
private theorem same (r s : g.Slot) (hb : r.1.val = s.1.val) (hm : r.2.1.val = s.2.1.val) :
    len r.2.1 = len s.2.1 ∧ (r.2.2.1.val = s.2.2.1.val →
    r.2.2.2.1.val = s.2.2.2.1.val → r.2.2.2.2.val = s.2.2.2.2.val → r = s) := by
  rcases r with ⟨r,m,v,b,c⟩
  rcases s with ⟨s,n,w,d,e⟩
  have E : r = s := Subtype.ext hb
  subst s
  have E : m = n := Subtype.ext hm
  subst n
  exact ⟨rfl,fun x y z => by
    have X : v = w := Fin.ext x
    have Y : b = d := Fin.ext y
    have Z : c = e := Fin.ext z
    rw [X,Y,Z]⟩

theorem sib_sib (b c : Rect d.P d.Q) :
    sibling g a gp (sibling g a gp i b) c = sibling g a gp i c := by
  obtain ⟨hb,hm,ho,_,_⟩ := sib_fields g a gp i b
  obtain ⟨bb,bm,bo,_,bp⟩ := sib_fields g a gp (sibling g a gp i b) c
  obtain ⟨cb,cm,co,_,cp⟩ := sib_fields g a gp i c
  apply g.enum.injective
  have E := bp.trans cp.symm
  exact (same g (g.enum (sibling g a gp (sibling g a gp i b) c)) (g.enum (sibling g a gp i c))
    (bb.trans (hb.trans cb.symm)) (bm.trans (hm.trans cm.symm))).2 (bo.trans (ho.trans co.symm))
    (congrArg (fun z => z.1.val) E) (congrArg (fun z => z.2.val) E)

theorem wired (e : Inputs d g i) (h : e.1.val = 1 ∨ e.1.val = l) :
    let k := wire g a gp i e
    g.columns.len k = g.columns.len i ∧ g.columns.order k = e.2.2.2.val ∧
    (e.2.2.2.val = g.columns.order i → k = sibling g a gp i e.2.1) := by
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
  refine ⟨(same g (g.enum k) (g.enum i) hb hm).1,ho,fun eq => ?_⟩
  obtain ⟨sb,sm,so,_,sp⟩ := sib_fields g a gp i e.2.1
  apply g.enum.injective
  exact (same g (g.enum k) (g.enum (sibling g a gp i e.2.1)) (hb.trans sb.symm)
    (hm.trans sm.symm)).2 (ho.trans (eq.trans so.symm))
    (hv.trans (congrArg (fun z => z.1.val) sp).symm) (hw.trans (congrArg (fun z => z.2.val) sp).symm)

end II161
