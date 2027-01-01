import ArticleOne.BCommonMod
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

structure Sample (M b D : ℕ) (e : S → ℕ) where
  n : ℕ
  m : ℕ
  hn : 0 < n
  hm : 0 < m
  same : n ≡ m [MOD M]
  left : ∀ i, ν n i < e i + b*(D+1)
  right : ∀ i, ν m i < e i + b*(D+1)

def Sample.diff (x : Sample M b D e) (u : ℕ → K) := u x.n - u x.m

theorem sample_test (a : Weight S M b D) (hs : Bases S) (norm : Normal S M e) :
    Periodic a.seq ↔ ∀ x : Sample M b D e, x.diff a.seq = 0 := by
  constructor
  · intro p x
    exact sub_eq_zero.mpr ((test13A a hs norm).2.2.mp p _ _ x.hn x.hm x.same)
  intro h
  apply (test13A a hs norm).2.1.mpr
  intro c v hv bd
  have pos := Nat.add_pos_right c.val a.indexPos
  obtain ⟨n,hn,rn,vn,_⟩ := realize a hs norm pos v hv
  have H : Allowed e (corner e (c.val+M)) (ν (c.val+M)) := by
    intro i; simp [corner]
  obtain ⟨m,hm,rm,vm,_⟩ := realize a hs norm pos _ H
  have E := sub_eq_zero.mp (h ⟨n,m,hn,hm,rn.trans rm.symm,by rwa [vn],by
    rw [vm]
    intro i
    exact (min_le_right _ _).trans_lt (Nat.lt_add_of_pos_right (Nat.mul_pos a.maskPos (by omega)))⟩)
  change a.seq n = a.seq m at E
  rwa [a.at_pos hn,a.at_pos hm,vn,vm,a.residue (rn.trans Nat.add_modEq_right),
    a.residue (rm.trans Nat.add_modEq_right)] at E

theorem sample_independent (a : I → Weight S M b D) (hs : Bases S)
    (norm : Normal S M e) (hm : 0 < M) (hb : 0 < b)
    (li : Independent (fun i => (a i).seq)) :
    LinearIndependent K (fun i (x : Sample M b D e) => x.diff (a i).seq) := by
  rw [Fintype.linearIndependent_iff]
  intro c z
  apply li c
  rw [show (fun n => ∑ i, c i * (a i).seq n) = (combine a hm hb c).seq from
    by funext n; simp [combine_seq]]
  apply (sample_test _ hs norm).mpr
  intro x
  have H := congrFun z x
  simpa [Sample.diff,combine_seq,mul_sub,Finset.sum_sub_distrib] using H
end I6B
