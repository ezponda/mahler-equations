import Core.Return166
noncomputable section
namespace II168
open II106 II150 II153 II154 II155 II156 II157 II159 II161 II164 II166 Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

private theorem predSum {v n : ℕ} (b : Fin v × Fin n) (f : Fin v × Fin n → O C) :
    (∑ z, if b.1 = z.1 ∧ z.2.val+1=b.2.val then f z else 0) =
      if h : 0 < b.2.val then f (b.1,⟨b.2.val-1,by omega⟩) else 0 := by
  split
  · rename_i h
    let u : Fin v × Fin n := (b.1,⟨b.2.val-1,by omega⟩)
    rw [sum_eq_single_of_mem u (mem_univ u),ite_eq_left (show b.1 = u.1 ∧ u.2.val+1=b.2.val from
      ⟨rfl,Nat.sub_add_cancel h⟩)]
    intro z _ hne
    refine ite_eq_right (fun e => hne (Prod.ext e.1.symm (Fin.ext ?_)))
    change z.2.val = b.2.val - 1
    omega
  apply sum_eq_zero
  intro z _
  exact ite_eq_right (by omega)

omit [CharP C l] in
private theorem site0 (p : Polynomial (II119.base l j)) (m : ℕ) :
    II155.i C (atSite C l j m p) =
      (p.map (redCoeffs l j C)).eval₂ w.world.c (w.world.x^m) := by
  rw [atSite,Polynomial.hom_eval₂,map_pow]
  rfl

include rep in
theorem zeroRow (y : Fin g.columns.count → O C) (i : Fin g.columns.count)
    (hi : g.columns.order i = 0) :
    let c := (g.columns.block i).1
    let m := g.columns.site i
    let b := II159.pos g a gp i
    bottom g r w y i = weightAt w.world m (t.A c) * w.σ (y i) +
      weightAt w.world m (t.B c) * ∑ v, U d w b.1 v * (w.σ (y (shift g a gp i v)))^l +
      if h : 0 < b.2.val then weightAt w.world m (t.D c) *
        w.σ (y (sibling g a gp i (b.1,⟨b.2.val-1,by omega⟩))) else 0 := by
  intro c m b
  let Y (z : Rect d.P d.Q) := w.σ (y (sibling g a gp i z))
  let A := weightAt w.world m (t.A c)
  let B := weightAt w.world m (t.B c)
  let D := weightAt w.world m (t.D c)
  let F (e : Inputs d g i) := if e.1.val = 1 ∨ e.1.val = l then
      II155.i C (atSite C l j m (factor t d c (g.columns.order i) b e)) *
        (if e.1.val = l then (w.σ (y (wire g a gp i e)))^l else w.σ (y (wire g a gp i e)))
      else 0
  have H (e : Inputs d g i) (h : F e ≠ 0) :
      (e.1.val = 1 ∨ e.1.val = l) ∧ e.2.2.2.val = g.columns.order i := by
    refine ⟨by by_contra hn; simp [F,hn] at h,?_⟩
    exact le_antisymm (earlier e) (hi.le.trans (Nat.zero_le _))
  have powz (p : Polynomial (II119.base l j)) : p^g.columns.order i = 1 := by rw [hi,pow_zero]
  have shortE (z : Rect d.P d.Q) :
      F (top (short t c) z) = (if b = z then A * Y z else 0) +
      (if b.1 = z.1 ∧ z.2.val+1=b.2.val then D * Y z else 0) := by
    have wireE := (wired g a gp i (top (short t _) z) (Or.inl rfl)).2.2 rfl
    unfold F
    rw [factorTop,powz,mul_one,site0 w,II161.one C j t c d.P d.Q _ rfl,nilShift C (d:=d),wireE]
    by_cases h : b = z <;> by_cases e : b.1 = z.1 <;> by_cases p : z.2.val+1=b.2.val <;>
      simp only [top,short,h,e,p,hp.out.ne_one.symm,true_or,ite_true,ite_false,true_and,false_and,
        Polynomial.eval₂_add,Polynomial.eval₂_zero,Polynomial.eval₂_mul,Polynomial.eval₂_C,
        map_zero,map_one,one_mul,zero_mul,zero_add,add_zero,A,D,Y,weightAt,add_mul] <;> simp
  have farE (z : Rect d.P d.Q) :
      F (top (far t c) z) = if b.2 = z.2 then B * (U d w b.1 z.1 * (Y z)^l) else 0 := by
    have wireE := (wired g a gp i (top (far t _) z) (Or.inr rfl)).2.2 rfl
    unfold F
    rw [factorTop,powz,mul_one,site0 w,II161.long C j t c d.P d.Q _ rfl,wireE]
    by_cases e : b.2 = z.2 <;> simp [e,far,top,U,weightAt,B,Y,Polynomial.eval₂_mul]; ring
  rw [bottomSum g a gp r rep w]
  change ∑ e, F e = _
  rw [sumTop F H]
  change (∑ z : Rect d.P d.Q, F (top (short t c) z)) + (∑ z : Rect d.P d.Q, F (top (far t c) z)) = _
  simp only [shortE,farE,sum_add_distrib]
  rw [predSum b (fun z => D * Y z),Fintype.sum_prod_type (f:=fun z : Rect d.P d.Q =>
    if b.2 = z.2 then B * (U d w b.1 z.1 * (Y z)^l) else 0)]
  simp only [sum_ite_eq,mem_univ,ite_true,← mul_sum]
  have sy : Y b = w.σ (y i) := by unfold Y b; rw [sib_self]
  rw [sy,add_right_comm]
end II168
