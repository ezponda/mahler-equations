import ArticleOne.BWindow
noncomputable section
namespace I6B
open ArticleI
variable {S : Alphabet} {M b D : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

theorem gap {i h n L Q : ℕ} (hi : i ≤ h) (hl : h < L) (d : L ∣ Q)
    (u : L ∣ n) (w : ¬ Q ∣ n) : h < (i+n)%Q := by
  by_contra! hle
  have E : i+n ≡ i [MOD L] := by simpa using (Nat.modEq_zero_iff_dvd.mpr u).add_left i
  have eq := (((Nat.mod_modEq (i+n) Q).of_dvd d).trans E).eq_of_lt_of_lt
    (hle.trans_lt hl) (hi.trans_lt hl)
  apply w
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl i)
    (show i+n ≡ i+0 [MOD Q] by rw [add_zero]; exact (Nat.mod_modEq _ _).symm.trans (congrArg (fun x => x % Q) eq)))

theorem other_shift (a : Weight S M b D) (hs : Bases S) (g : S) (one : ∀ i : S, i = g)
    {i j h n m s t : ℕ} (hi : i ≤ h) (hj : j ≤ h) (ne : j ≠ i) (hl : h < g.val^s)
    (st : s ≤ t) (hn : 0 < n) (hm : 0 < m) (q : n ≡ m [MOD M])
    (u : g.val^s ∣ n) (v : g.val^s ∣ m) :
    cut (g.val^t) a.seq (i+n-j) = cut (g.val^t) a.seq (i+m-j) := by
  have aux (x : ℕ) (p : 0 < x) (d : g.val^s ∣ x) :
      j < i+x ∧ ¬ g.val^s ∣ i+x-j := by
    have := Nat.le_of_dvd p d
    refine ⟨by omega,?_⟩
    intro bad
    have E : i+x ≡ i [MOD g.val^s] := by simpa using (Nat.modEq_zero_iff_dvd.mpr d).add_left i
    have F := (Nat.modEq_zero_iff_dvd.mpr bad).add_right j
    rw [Nat.sub_add_cancel (by omega),zero_add] at F
    exact ne ((F.symm.trans E).eq_of_lt_of_lt (by omega) (by omega))
  obtain ⟨l,r⟩ := aux n hn u
  obtain ⟨l',r'⟩ := aux m hm v
  have p := Nat.sub_pos_of_lt l
  have p' := Nat.sub_pos_of_lt l'
  have E := Nat.ModEq.sub_right l.le l'.le
    (((Nat.modEq_zero_iff_dvd.mpr u).trans (Nat.modEq_zero_iff_dvd.mpr v).symm).add_left i)
  have low : padicValNat g.val (i+n-j) < s := lt_of_not_ge
    (fun z => r ((padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' p.ne').mpr z))
  have ev : (ν (i+n-j) : S → ℕ) = ν (i+m-j) := by
    funext k
    rw [one k]
    exact frozen (hs.gt g) p p' E low
  rw [cut,cut,ite_eq_right (mt (dvd_trans (pow_dvd_pow _ st)) r),
    ite_eq_right (mt (dvd_trans (pow_dvd_pow _ st)) r'),a.at_pos p,a.at_pos p',
    a.residue (Nat.ModEq.sub_right l.le l'.le (q.add_left i)),ev]

def convolution (a : I → Weight S M b D) (c : ℕ → I → K) (h Q n : ℕ) :=
  ∑ j ∈ Finset.range (h+1), ∑ l, c j l * cut Q (a l).seq (n-j)

theorem gradient (a : I → Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) (one : ∀ i : S, i = g) (hi : Independent fun i => (a i).seq)
    (c : ℕ → I → K) {i h : ℕ} (le : i ≤ h) (nz : ∃ l, c i l ≠ 0) :
    ∃ s : ℕ, e g ≤ s ∧ h < g.val^s ∧ g.val^s ≤ g.val*(h+1)*M ∧
      ∃ N, h < N % (g.val^(s+b*(D+1))) ∧ convolution a c h (g.val^(s+b*(D+1))) N ≠ 0 := by
  classical
  obtain ⟨l,nl⟩ := nz
  let A := combine a (a l).indexPos (a l).maskPos (c i)
  have eq (n : ℕ) : A.seq n = ∑ j, c i j * (a j).seq n := combine_seq _ _ _ _ _
  have np : ¬ Periodic A.seq := by
    intro p
    rw [show A.seq = _ from funext eq] at p
    exact nl (hi _ p l)
  obtain ⟨s,se,hl,ub,n,m,hn,hm,q,u,v,w,z,diff⟩ := high_window A hs norm g one np h
  let Q := g.val^(s+b*(D+1))
  have d : g.val^s ∣ Q := pow_dvd_pow _ (Nat.le_add_right _ _)
  have neq : convolution a c h Q (i+n) ≠ convolution a c h Q (i+m) := by
    intro bad
    let F (x j : ℕ) := ∑ k, c j k * cut Q (a k).seq (i+x-j)
    let R := Finset.range (h+1)
    have mem : i ∈ R := Finset.mem_range.mpr (by omega)
    have same : ∑ j ∈ R.erase i, F n j = ∑ j ∈ R.erase i, F m j := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨ne,jr⟩ := Finset.mem_erase.mp hj
      exact Finset.sum_congr rfl fun k _ => congrArg (c j k * ·)
        (other_shift (a k) hs g one le (Nat.le_of_lt_succ (Finset.mem_range.mp jr)) ne
          hl (Nat.le_add_right _ _) hn hm q u v)
    change ∑ j ∈ R, F n j = ∑ j ∈ R, F m j at bad
    rw [← Finset.sum_erase_add _ _ mem, ← Finset.sum_erase_add R (F m) mem,same] at bad
    apply diff
    rw [eq,eq]
    change ¬ Q ∣ n at w
    change ¬ Q ∣ m at z
    simpa [F,cut,w,z] using add_left_cancel bad
  refine ⟨s,se,hl,ub,?_⟩
  by_cases k : convolution a c h Q (i+n) = 0
  · exact ⟨i+m,gap le hl d v z,fun h0 => neq (k.trans h0.symm)⟩
  exact ⟨i+n,gap le hl d u w,k⟩
end I6B
