import Core.Return159
noncomputable section
namespace II159
open II106 II150 II151 II153 II154 II157
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N} {T : Tags N G} {d : Pair l j T J}

theorem bounds (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (i : Fin g.columns.count) :
    g.columns.vpos i < d.P.natDegree ∧ g.columns.wpos i < d.Q.natDegree ∧
    g.columns.order i ≤ J := by
  have v := (g.enum i).2.2.2.1.isLt
  have w := (g.enum i).2.2.2.2.isLt
  have V (z : Σ i, G i) : g.par.v z + 1 = d.P.natDegree := by rw [gp,a.V]
  have W (z : Σ i, G i) : g.par.w z + 1 = d.Q.natDegree := by rw [gp,a.W]
  exact ⟨v.trans_eq (V _),w.trans_eq (W _),
    Nat.le_of_lt_succ (g.enum i).2.2.1.isLt⟩

theorem locate (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (i : Fin g.columns.count) (e : ↥(alphabet t (g.columns.block i).1))
    (b : Rect d.P d.Q) (v : ℕ) (hv : v ≤ g.columns.order i)
    (needed : (if e.val = 1 ∨ e.val = l then 0 else 1) < g.columns.len i) :
    ∃ k : Fin g.columns.count, g.columns.block k = g.columns.block i ∧
      g.columns.site k = (if e.val = 1 ∨ e.val = l then 1 else e.val)*g.columns.site i ∧
      g.columns.order k = v ∧ g.columns.vpos k = b.1.val ∧ g.columns.wpos k = b.2.val ∧
      g.columns.len i ≤ g.columns.len k + (if e.val = 1 ∨ e.val = l then 0 else 1) := by
  let B := (g.enum i).1
  have step : ∃ c : g.Sites B,
      c.val = (if e.val = 1 ∨ e.val = l then 1 else e.val)*g.columns.site i ∧
      g.columns.len i ≤ len c + (if e.val = 1 ∨ e.val = l then 0 else 1) := by
    by_cases h : e.val = 1 ∨ e.val = l
    · simp only [ite_eq_left h,one_mul,add_zero]
      exact ⟨(g.enum i).2.1,rfl,le_rfl⟩
    simp only [ite_eq_right h] at needed ⊢
    have he : e.val ∈ t.more (g.columns.block i).1 := by
      simpa only [alphabet,Finset.mem_insert, (not_or.mp h).1,(not_or.mp h).2,false_or] using e.property
    exact child (g.enum i).2.1 needed e.val he
  obtain ⟨c,hc,hlen⟩ := step
  let s : g.Slot := ⟨B,c,⟨v,Nat.lt_succ_of_le (hv.trans (bounds g a gp i).2.2)⟩,
    ⟨b.1.val,by rw [gp,a.V]; exact b.1.isLt⟩,⟨b.2.val,by rw [gp,a.W]; exact b.2.isLt⟩⟩
  obtain ⟨k,hk⟩ := g.enum.surjective s
  refine ⟨k,?_⟩
  simp only [Grid.columns,Grid.lengths]
  rw [hk]
  exact ⟨rfl,hc,rfl,rfl,rfl,hlen⟩
end II159
