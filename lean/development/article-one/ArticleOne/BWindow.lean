import ArticleOne.BExtract
noncomputable section
namespace I6B
open ArticleI MvPolynomial
variable {S : Alphabet} {M b D : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

def combine (a : I → Weight S M b D) (hm : 0 < M) (hb : 0 < b) (c : I → K) :
    Weight S M b D :=
  ⟨hm,hb,fun r τ => ∑ i, C (c i) * (a i).A r τ, by
    intro r τ
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact (a i).bound _ _)⟩

theorem combine_seq (a : I → Weight S M b D) (hm : 0 < M) (hb : 0 < b) (c : I → K) (n : ℕ) :
    (combine a hm hb c).seq n = ∑ i, c i * (a i).seq n := by
  by_cases hn : n = 0 <;> simp [Weight.seq,combine,hn]

theorem window (a : Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) (one : ∀ i : S, i = g) (np : ¬ Periodic a.seq) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n ≡ m [MOD M] ∧
      g.val ^ e g ∣ n ∧ g.val ^ e g ∣ m ∧
      ¬ g.val ^ (e g + b*(D+1)) ∣ n ∧ ¬ g.val ^ (e g + b*(D+1)) ∣ m ∧
      a.seq n ≠ a.seq m := by
  have H := mt (test13A a hs norm).2.1.mpr np
  unfold Grid at H
  push Not at H
  obtain ⟨c,v,hv,small,ne⟩ := H
  let x := c.val+M
  have p : 0 < x := Nat.add_pos_right _ a.indexPos
  have free : e g ≤ ν x g := by
    by_contra! h
    apply ne
    congr 1
    funext i
    rw [one i]
    change v g = min (ν x g) (e g)
    have E : min (v g) (e g) = min (ν x g) (e g) := hv g
    omega
  obtain ⟨n,hn,qn,en,_⟩ := realize a hs norm p v hv
  obtain ⟨m,hm,qm,em,_⟩ := realize a hs norm p (corner e x) (by intro i; simp [corner])
  have ln : padicValNat g.val n = v g := congrFun en g
  have lm : padicValNat g.val m = e g := (congrFun em g).trans (min_eq_right free)
  refine ⟨n,m,hn,hm,qn.trans qm.symm,?_,?_,?_,?_,?_⟩
  · rw [padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' hn.ne',ln]
    exact le_trans (by rw [hv g]; exact le_min free le_rfl) (min_le_left (v g) (e g))
  · rw [padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' hm.ne',lm]
  · rw [padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' hn.ne',ln]
    exact not_le.mpr (small g)
  · rw [padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' hm.ne',lm]
    have := Nat.mul_pos a.maskPos (Nat.zero_lt_succ D)
    exact not_le.mpr (Nat.lt_add_of_pos_right this)
  · rw [a.at_pos hn,a.at_pos hm,a.residue (qn.trans Nat.add_modEq_right),
      a.residue (qm.trans Nat.add_modEq_right),en,em]
    exact ne

theorem high_window (a : Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) (one : ∀ i : S, i = g) (np : ¬ Periodic a.seq) (h : ℕ) :
    ∃ s : ℕ, e g ≤ s ∧ h < g.val^s ∧ g.val^s ≤ g.val*(h+1)*M ∧
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n ≡ m [MOD M] ∧
      g.val ^ s ∣ n ∧ g.val ^ s ∣ m ∧
      ¬ g.val ^ (s + b*(D+1)) ∣ n ∧ ¬ g.val ^ (s + b*(D+1)) ∣ m ∧
      a.seq n ≠ a.seq m := by
  let r := Nat.log g.val (h+1) + 1
  let s := r + e g
  have p := hs.gt g
  have hM := a.indexPos
  have gp : 0 < g.val := by omega
  have hl : 0 < g.val^r*M := by positivity
  have d : M ∣ g.val^r*M := dvd_mul_left _ _
  obtain ⟨N,E,C⟩ := norm g
  have norm' : Normal S (g.val^r*M) (fun _ => s) := by
    intro i
    rw [one i]
    exact ⟨N,by change g.val^r*M = g.val^(r+e g)*N; rw [E,pow_add g.val r (e g),mul_assoc],C⟩
  have A := a.refine_seq hl d
  obtain ⟨n,m,hn,hm,q,u,v,w,z,l⟩ := window (a.refineMod hl) hs norm' g one (by rwa [A])
  rw [A] at l
  refine ⟨s,Nat.le_add_left _ _,?_,?_,n,m,hn,hm,q.of_dvd d,u,v,w,z,l⟩
  · exact lt_trans (Nat.lt_succ_self h) ((Nat.lt_pow_succ_log_self p (h+1)).trans_le
      (Nat.pow_le_pow_right gp (Nat.le_add_right r (e g))))
  · unfold s r
    rw [pow_add,pow_succ']
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega)))
      (Nat.le_of_dvd hM (by rw [E]; exact dvd_mul_right _ _))
end I6B
