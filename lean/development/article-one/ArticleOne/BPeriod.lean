import ArticleOne.BLine
noncomputable section
namespace I6B
open ArticleI
variable {S : Alphabet} {M b D n m : ℕ} {e : S → ℕ}

def corner (e : S → ℕ) (n : ℕ) (i : S) := min (ν n i) (e i)

theorem corner_eq (hs : Bases S) (norm : Normal S M e) (hn : 0 < n) (hm : 0 < m)
    (h : n ≡ m [MOD M]) : corner e n = corner e m := by
  funext i
  obtain ⟨N,eq,_⟩ := norm i
  have E := h.of_dvd (show i.val ^ e i ∣ M by rw [eq]; exact dvd_mul_right _ _)
  unfold corner ν
  by_cases l : padicValNat i.val n < e i
  · rw [frozen (hs.gt i) hn hm E l]
  by_cases k : padicValNat i.val m < e i
  · rw [frozen (hs.gt i) hm hn E.symm k]
  omega

theorem periodic_line (a : Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (hp : Periodic a.seq) (hn : 0 < n) (g : S) (free : e g ≤ ν n g)
    (s : ℕ) : a.read n (Function.update (ν n) g s) = a.seq n := by
  obtain ⟨T,ht,h⟩ := hp
  obtain ⟨f,r,H,L⟩ := vary hs norm hn g free ht
  have aux (u : ℕ) : a.read n (Function.update (ν n) g u) = a.seq (f (r+e g)) := by
    apply interpolate a n _ g u (u+b*(r+e g)) (by simp [Nat.ModEq])
    intro j _
    have hle : r+e g ≤ u+b*(r+e g)+b*j := by
      have := Nat.mul_le_mul_right (r+e g) (show 1 ≤ b from a.maskPos)
      rw [one_mul] at this
      omega
    obtain ⟨p,q,z⟩ := H _ ((Nat.le_add_left _ _).trans hle)
    rw [← z, ← a.residue q, ← a.at_pos p]
    exact h _ _ p (H _ (Nat.le_add_left _ _)).1 (L _ _ (by omega) (by omega))
  have k := aux (ν n g)
  rw [Function.update_eq_self, ← a.at_pos hn] at k
  exact (aux s).trans k.symm

def Allowed (e v w : S → ℕ) := ∀ i, min (v i) (e i) = min (w i) (e i)

theorem realize (a : Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (hn : 0 < n) (v : S → ℕ) (hv : Allowed e v (ν n)) :
    ∃ m, 0 < m ∧ m ≡ n [MOD M] ∧ (ν m : S → ℕ) = v ∧
      (Periodic a.seq → a.seq m = a.seq n) := by
  classical
  suffices H : ∀ F : Finset S, ∃ m, 0 < m ∧ m ≡ n [MOD M] ∧
      (∀ i ∈ F, ν m i = v i) ∧ (Periodic a.seq → a.seq m = a.seq n) by
    obtain ⟨m,p,q,k,z⟩ := H Finset.univ
    exact ⟨m,p,q,funext fun i => k i (Finset.mem_univ _),z⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨n,hn,Nat.ModEq.refl _,by simp,fun _ => rfl⟩
  | @insert g F hg ih =>
    obtain ⟨m,p,q,k,z⟩ := ih
    have eq : min (v g) (e g) = min (ν m g) (e g) :=
      (hv g).trans (congrFun (corner_eq hs norm p hn q).symm g)
    by_cases h : ν m g = v g
    · exact ⟨m,p,q,by intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi; exact h; exact k i hi,z⟩
    have free : e g ≤ ν m g := by omega
    obtain ⟨f,_,H,_⟩ := vary hs norm p g free (T := 1) (by decide)
    obtain ⟨p',q',k'⟩ := H (v g) (by omega)
    refine ⟨_,p',q'.trans q,?_,?_⟩
    · intro i hi
      rw [k']
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
      · rw [Function.update_of_ne (show i ≠ g by rintro rfl; contradiction),k i hi]
    · intro hp
      rw [a.at_pos p', a.residue q', k',periodic_line a hs norm hp p g free,z hp]

def ConstantClasses (a : Weight S M b D) (e : S → ℕ) :=
  ∀ c : Fin M, ∀ v, Allowed e v (ν (c.val+M)) →
    a.read c.val v = a.read c.val (corner e (c.val+M))

def Grid (a : Weight S M b D) (e : S → ℕ) :=
  ∀ c : Fin M, ∀ v, Allowed e v (ν (c.val+M)) →
    (∀ i, v i < e i + b*(D+1)) →
    a.read c.val v = a.read c.val (corner e (c.val+M))

theorem classes_of_periodic (a : Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (hp : Periodic a.seq) : ConstantClasses a e := by
  intro c v hv
  have aux (w : S → ℕ) (hw : Allowed e w (ν (c.val+M))) :
      a.read c.val w = a.seq (c.val+M) := by
    obtain ⟨m,p,q,z,k⟩ := realize a hs norm (Nat.add_pos_right _ a.indexPos) w hw
    rw [← z,← a.residue (q.trans Nat.add_modEq_right),← a.at_pos p,k hp]
  exact (aux v hv).trans (aux _ (by intro i; simp [corner])).symm

theorem classes_of_grid (a : Weight S M b D) (test : Grid a e) : ConstantClasses a e := by
  classical
  intro c
  suffices H : ∀ F : Finset S, ∀ v, Allowed e v (ν (c.val+M)) →
      (∀ i, i ∉ F → v i < e i + b*(D+1)) →
      a.read c.val v = a.read c.val (corner e (c.val+M)) from
    fun v hv => H Finset.univ v hv (by simp)
  intro F
  induction F using Finset.induction_on with
  | empty => exact fun v hv k => test c v hv (fun i => k i (by simp))
  | @insert g F _ ih =>
    intro v hv h
    by_cases small : v g < e g
    · apply ih v hv
      intro i hi
      by_cases eq : i = g
      · subst i; omega
      exact h i (by simp [eq,hi])
    let t := e g + (v g - e g)%b
    have ht : t ≡ v g [MOD b] := by
      unfold t
      conv => rhs; rw [← Nat.add_sub_of_le (le_of_not_gt small)]
      exact Nat.ModEq.add_left _ (by simp [Nat.ModEq])
    refine (congrArg (a.read c.val) (Function.update_eq_self g v).symm).trans ?_
    apply interpolate a _ v g _ t ht
    intro j hj
    apply ih
    · intro i
      by_cases eq : i = g
      · subst i
        rw [Function.update_self, hv g |>.symm]
        unfold t
        omega
      rw [Function.update_of_ne eq]
      exact hv i
    · intro i hi
      by_cases eq : i = g
      · subst i
        rw [Function.update_self, Nat.mul_succ]
        unfold t
        have := Nat.mod_lt (v g - e g) a.maskPos
        have := Nat.mul_le_mul_left b hj
        omega
      rw [Function.update_of_ne eq]
      exact h i (by simp [eq,hi])

def HasPeriod (M : ℕ) (u : ℕ → K) :=
  ∀ n m, 0 < n → 0 < m → n ≡ m [MOD M] → u n = u m

theorem period_of_classes (a : Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (h : ConstantClasses a e) : HasPeriod M a.seq := by
  intro n m hn hm eq
  let c : Fin M := ⟨n % M,Nat.mod_lt _ a.indexPos⟩
  have hc : n ≡ c.val [MOD M] := by simp [Nat.ModEq,c]
  have aux (u : ℕ) (p : 0 < u) (q : u ≡ c.val [MOD M]) :
      a.seq u = a.read c.val (corner e (c.val+M)) := by
    rw [a.at_pos p,a.residue q]
    apply h
    exact fun i => congrFun (corner_eq hs norm p (Nat.add_pos_right _ a.indexPos)
      (q.trans Nat.add_modEq_right.symm)) i
  exact (aux n hn hc).trans (aux m hm (eq.symm.trans hc)).symm

theorem test13A (a : Weight S M b D) (hs : Bases S) (norm : Normal S M e) :
    (Periodic a.seq ↔ ConstantClasses a e) ∧ (Periodic a.seq ↔ Grid a e) ∧
    (Periodic a.seq ↔ HasPeriod M a.seq) := by
  have P := classes_of_periodic a hs norm
  have Q : ConstantClasses a e → Periodic a.seq :=
    fun h => ⟨M,a.indexPos,period_of_classes a hs norm h⟩
  exact ⟨⟨P,Q⟩,⟨fun h c v hv _ => P h c v hv,fun t => Q (classes_of_grid a t)⟩,
    ⟨fun h => period_of_classes a hs norm (P h),fun h => ⟨M,a.indexPos,h⟩⟩⟩

theorem allModuli (a : Weight S M b D) (hs : Bases S) :
    ∃ (L r : ℕ) (hl : 0 < L), M ∣ L ∧ Normal S L (fun _ => r) ∧
      r ≤ Nat.log 2 M ∧ L ≤ M * prodBase S ^ Nat.log 2 M ∧
      (a.refineMod hl).seq = a.seq ∧
      (Periodic a.seq ↔ Grid (a.refineMod hl) (fun _ => r)) ∧
      (Periodic a.seq ↔ HasPeriod L a.seq) := by
  obtain ⟨L,r,p,d,n,h,k⟩ := normalize hs a.indexPos
  refine ⟨L,r,p,d,n,h,k,a.refine_seq p d,?_⟩
  have t := (test13A (a.refineMod p) hs n).2
  rw [a.refine_seq p d] at t
  exact t
end I6B
