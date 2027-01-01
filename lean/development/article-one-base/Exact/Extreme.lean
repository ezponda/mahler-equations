import Exact.Operators

/-! Detect a noncyclotomic pole by the largest dilation. No analytic
continuation, choice of an absolute value or partial fractions is required. -/
noncomputable section
namespace ArticleI
open Polynomial
open scoped Classical

def torsionPoint (w : ℂ) := ∃ m : ℕ, 0 < m ∧ w^m = 1

def precedes (v u : ℂ) := ∃ m n : ℕ, 0 < n ∧ n < m ∧ v^m = u^n

theorem precedesTrans {v u t : ℂ} (h : precedes v u) (g : precedes u t) : precedes v t := by
  obtain ⟨m,n,hn,e,eq⟩ := h
  obtain ⟨a,b,hb,k,w⟩ := g
  refine ⟨m*a,n*b,Nat.mul_pos hn hb,Nat.mul_lt_mul_of_lt_of_lt e k,?_⟩
  rw [pow_mul,eq,← pow_mul,Nat.mul_comm n a,pow_mul,w,← pow_mul,Nat.mul_comm b n]

theorem precedesSelf {u : ℂ} (hu : u ≠ 0) (h : precedes u u) : torsionPoint u := by
  obtain ⟨m,n,_,lt,e⟩ := h
  refine ⟨m-n,Nat.sub_pos_of_lt lt,mul_right_cancel₀ (pow_ne_zero n hu) ?_⟩
  rw [← pow_add,Nat.sub_add_cancel lt.le,e,one_mul]

theorem extremePoint {s : Finset ℂ} (he : s.Nonempty)
    (hs : ∀ u ∈ s, u ≠ 0 ∧ ¬torsionPoint u) :
    ∃ u ∈ s, ∀ v ∈ s, ¬precedes v u := by
  let pred (a : ℂ) := s.filter (fun x => precedes x a)
  obtain ⟨u,hu,low⟩ := Finset.exists_min_image s (fun a => (pred a).card) he
  refine ⟨u,hu,?_⟩
  intro v hv e
  have sub : pred v ⊂ pred u := by
    constructor
    · intro x hx
      obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,precedesTrans h e⟩
    · intro back
      have hh := Finset.mem_filter.mp (back (show v ∈ pred u from Finset.mem_filter.mpr ⟨hv,e⟩))
      exact (hs v hv).2 (precedesSelf (hs v hv).1 hh.2)
  exact (not_lt_of_ge (low v hv)) (Finset.card_lt_card sub)

theorem composeSeries {d : ℕ} (hd : 0 < d) (N : K[X]) :
    ((N.comp (X^d) : K[X]) : Series) = PowerSeries.expand d hd.ne' (N : Series) := by
  induction N using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coe_add,hp,hq,coe_add,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,coe_mul,coe_pow,coe_pow,
      coe_X,coe_C,coe_mul,coe_C,coe_pow,coe_X,map_mul,map_pow,PowerSeries.expand_X]
    simp
    exact ((PowerSeries.expand d hd.ne').commutes a).symm

theorem composeRep {f : Series} {N D : K[X]} (h : Represents f N D)
    {d : ℕ} (hd : 0 < d) : Represents (V d f) (N.comp (X^d)) (D.comp (X^d)) := by
  constructor
  · simpa [eval_comp,zero_pow hd.ne'] using h.1
  · rw [composeSeries hd,composeSeries hd,Vexpand hd.ne',← map_mul,h.2]

def regularSpace (w : ℂ) : Submodule K Series where
  carrier := {f | ∃ N D, Represents f N D ∧ D.eval₂ embed w ≠ 0}
  zero_mem' := ⟨0,1,by simp [Represents]⟩
  add_mem' := by
    rintro f g ⟨N,D,⟨hD,hf⟩,hd⟩ ⟨M,E,⟨hE,hg⟩,he⟩
    refine ⟨E*N+D*M,D*E,⟨by rw [eval_mul]; exact mul_ne_zero hD hE,?_⟩,
      by rw [eval₂_mul]; exact mul_ne_zero hd he⟩
    rw [coe_mul,mul_add,coe_add,coe_mul,coe_mul,← hf,← hg]
    ring
  smul_mem' := by
    rintro c f ⟨N,D,⟨hD,hf⟩,hd⟩
    refine ⟨C c*N,D,⟨hD,?_⟩,hd⟩
    rw [PowerSeries.smul_eq_C_mul,coe_mul,coe_C,← hf]
    ring

theorem noRemovedPole {f : Series} {N D : K[X]} (h : Represents f N D)
    {w : ℂ} (hf : f ∈ regularSpace w) (hd : D.eval₂ embed w = 0) :
    N.eval₂ embed w = 0 := by
  obtain ⟨A,B,g,b⟩ := hf
  have e := congrArg (eval₂ embed w) (crossIdentity h g)
  rw [eval₂_mul,eval₂_mul,hd,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_right b

theorem maximalPole {S : Alphabet} (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    {f : Series} (hz : PowerSeries.constantCoeff f = 0)
    (h : f ∈ rational) (hr : AllowedRHS (applyOp S P f)) : AllowedRHS f := by
  obtain ⟨A,B,g⟩ := h
  obtain ⟨N,D,h,cop,_⟩ := reduced g
  refine ⟨hz,N,D,h,?_⟩
  change ∀ w, D.eval₂ embed w = 0 → torsionPoint w
  intro root hroot
  by_contra bad
  let s := (D.map embed).roots.toFinset.filter fun w => ¬torsionPoint w
  have mem (w : ℂ) : w ∈ s ↔ D.eval₂ embed w = 0 ∧ ¬torsionPoint w := by
    have nz : D.map embed ≠ 0 := by
      intro e
      have t := congrArg (eval (embed 0)) e
      rw [eval_map,eval₂_at_apply,eval_zero] at t
      exact h.1 (embed.injective (t.trans (map_zero embed).symm))
    simp only [s,Finset.mem_filter,Multiset.mem_toFinset,mem_roots nz,IsRoot,eval_map]
  have good (w) (hw : w ∈ s) : w ≠ 0 ∧ ¬torsionPoint w := by
    obtain ⟨eq,b⟩ := (mem w).mp hw
    refine ⟨?_,b⟩
    rintro rfl
    rw [← map_zero embed,eval₂_at_apply] at eq
    exact h.1 (embed.injective (eq.trans (map_zero embed).symm))
  obtain ⟨u,hu,minimal⟩ := extremePoint (s:=s) ⟨root,(mem _).mpr ⟨hroot,bad⟩⟩ good
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image _ (index S) (MvPolynomial.support_nonempty.mpr hp)
  obtain ⟨w,ew⟩ := IsAlgClosed.exists_pow_nat_eq u (indexPos hs i)
  have non (d : ℕ) (hd : 0 < d) : ¬torsionPoint (w^d) := by
    rintro ⟨m,hm,e⟩
    apply (good u hu).2
    refine ⟨d*m,Nat.mul_pos hd hm,?_⟩
    rw [← ew,← pow_mul,Nat.mul_comm,pow_mul,pow_mul,e,one_pow]
  have reg : applyOp S P f ∈ regularSpace w := by
    obtain ⟨_,U,W,g,c⟩ := hr
    exact ⟨U,W,g,fun e => non 1 Nat.one_pos (by rw [pow_one]; exact c w e)⟩
  have others : ∑ j ∈ P.support.erase i, P.coeff j • V (index S j) f ∈ regularSpace w := by
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
    have lt := lt_of_le_of_ne (top j hj) (fun e => ne (indexInj hs e))
    apply Submodule.smul_mem
    refine ⟨_,_,composeRep h (indexPos hs j),?_⟩
    rw [eval₂_comp,eval₂_pow,eval₂_X]
    intro e
    apply minimal _ ((mem _).mpr ⟨e,non _ (indexPos hs j)⟩)
    exact ⟨_,_,indexPos hs j,lt,by rw [← ew,← pow_mul,← pow_mul,Nat.mul_comm]⟩
  rw [applyOp,← Finset.sum_erase_add _ _ hi] at reg
  have last := (Submodule.add_mem_iff_right _ others).mp reg
  have regular : V (index S i) f ∈ regularSpace w := by
    simpa only [inv_smul_smul₀ (MvPolynomial.mem_support_iff.mp hi)] using
      (regularSpace w).smul_mem (P.coeff i)⁻¹ last
  have du := ((mem u).mp hu).1
  have nu := noRemovedPole (composeRep h (indexPos hs i)) regular
    (by rw [eval₂_comp,eval₂_pow,eval₂_X,ew,du])
  rw [eval₂_comp,eval₂_pow,eval₂_X,ew] at nu
  obtain ⟨a,b,e⟩ := cop
  have eq := congrArg (eval₂ embed u) e
  simp [eval₂_add,eval₂_mul,nu,du] at eq
end ArticleI
