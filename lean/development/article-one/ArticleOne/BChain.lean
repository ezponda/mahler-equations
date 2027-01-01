import ArticleOne.BHigh
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D l : ℕ}

theorem lift_mul (a b : ℕ) (u : ℕ → K) (n : ℕ) :
    liftSeq a (liftSeq b u) n = liftSeq (a*b) u n := by
  by_cases d : a ∣ n
  · have E : b ∣ n/a ↔ a*b ∣ n := by
      by_cases z : a = 0
      · subst a; simp [show n = 0 from (zero_dvd_iff.mp d)]
      obtain ⟨m,rfl⟩ := d
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero z),Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero z)]
    simp [liftSeq,d,E,Nat.div_div_eq_div_mul]
  have h : ¬ a*b ∣ n := fun p => d (dvd_trans (dvd_mul_right _ _) p)
  simp [liftSeq,d,h]

theorem delta_comm (D l a b : ℕ) (u : ℕ → K) :
    delta D l a (delta D l b u) = delta D l b (delta D l a u) := by
  have E (q g n : ℕ) : liftSeq q (delta D l g u) n =
      ∑ k ∈ Finset.range (D+1+1), diffCoeff D k • liftSeq (q*g^(l*(D+1-k))) u n := by
    simp only [← lift_mul]
    by_cases h : q ∣ n <;> simp [liftSeq,h,delta]
  funext n
  conv_lhs => rw [delta]
  conv_rhs => rw [delta]
  simp only [E,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm,mul_comm (a^_)]

def chain (D l : ℕ) (u : ℕ → K) : List S → ℕ → K
  | [] => u
  | g :: t => delta D l g.val (chain D l u t)

theorem chain_comm (D l G : ℕ) (u : ℕ → K) (t : List S) :
    chain D l (delta D l G u) t = delta D l G (chain D l u t) := by
  induction t with
  | nil => rfl
  | cons g t ih => rw [chain,ih,delta_comm,chain]

theorem delta_preserve {G Q : ℕ} (co : Q.Coprime G) (u : ℕ → K)
    (h : ∀ n : ℕ, 0 < n → Q ∣ n → u n = 0) (n : ℕ) (hn : 0 < n) (dv : Q ∣ n) :
    delta D l G u n = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  let p := G^(l*(D+1-k))
  by_cases d : p ∣ n
  · have hp : 0 < p := Nat.pos_of_dvd_of_pos d hn
    have H := h (n/p) (Nat.div_pos (Nat.le_of_dvd hn d) hp)
      ((co.pow_right (l*(D+1-k))).dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' d]; exact dv))
    change diffCoeff D k • liftSeq p u n = 0
    simp [liftSeq,d,H]
  change diffCoeff D k • liftSeq p u n = 0
  simp [liftSeq,d]

theorem chain_kill (hs : Bases S) (u : ℕ → K) (g : S) (e : ℕ)
    (kill : ∀ n : ℕ, 0 < n → g.val^e ∣ n → delta D l g.val u n = 0)
    (t : List S) (mem : g ∈ t) (nd : t.Nodup) :
    ∀ n : ℕ, 0 < n → g.val^e ∣ n → chain D l u t n = 0 := by
  induction t with
  | nil => simp at mem
  | cons i t ih =>
    obtain ⟨out,nt⟩ := List.nodup_cons.mp nd
    rw [chain]
    rcases List.mem_cons.mp mem with rfl | m
    · rw [← chain_comm]
      clear ih nt mem nd
      induction t with
      | nil => exact kill
      | cons j t ih =>
        rw [chain]
        simp only [List.mem_cons,not_or] at out
        exact delta_preserve ((hs.cop out.1).pow_left e) _ (ih out.2)
    exact delta_preserve ((hs.cop (show g ≠ i by rintro rfl; contradiction)).pow_left e) _ (ih m nt)

def factor (D l : ℕ) (t : List S) := (t.map fun g => g.val^(l*(D+1))).prod

theorem chain_same (a : Weight S M b D) (hs : Bases S) (t : List S)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (r : n ≡ m [MOD factor D l t * M]) (v : (ν n : S → ℕ) = ν m) :
    chain D l a.seq t n = chain D l a.seq t m := by
  induction t generalizing n m with
  | nil =>
    rw [chain,a.at_pos hn,a.at_pos hm,v]
    exact a.residue (r.of_dvd (dvd_mul_left _ _)) _
  | cons g t ih =>
    rw [chain]
    apply Finset.sum_congr rfl
    intro k _
    let j := l*(D+1-k)
    let p := g.val^j
    have gp : 0 < g.val := by have := hs.gt g; omega
    have hp : 0 < p := pow_pos gp _
    have R : n ≡ m [MOD p * (factor D l t * M)] := by
      apply r.of_dvd
      simp only [factor,List.map_cons,List.prod_cons,mul_assoc]
      exact mul_dvd_mul (pow_dvd_pow g.val (Nat.mul_le_mul_left l (Nat.sub_le (D+1) k))) dvd_rfl
    have eq := R.dvd_iff (dvd_mul_right _ _)
    change diffCoeff D k • liftSeq p _ n = diffCoeff D k • liftSeq p _ m
    by_cases dn : p ∣ n
    · have dm := eq.mp dn
      have pn := Nat.div_pos (Nat.le_of_dvd hn dn) hp
      have pm := Nat.div_pos (Nat.le_of_dvd hm dm) hp
      simp only [liftSeq,dn,dm,ite_true]
      congr 1
      apply ih pn pm
      · apply Nat.ModEq.mul_left_cancel' hp.ne'
        rwa [Nat.mul_div_cancel' dn,Nat.mul_div_cancel' dm]
      have E := shift_single hs g pn j
      have F := shift_single hs g pm j
      rw [show g.val ^ j = p from rfl,Nat.mul_div_cancel' dn,v] at E
      rw [show g.val ^ j = p from rfl,Nat.mul_div_cancel' dm] at F
      funext i
      have H := congrFun (E.symm.trans F) i
      by_cases hi : i = g
      · subst i; simpa using H
      simpa [hi] using H
    simp [liftSeq,dn,mt eq.mpr dn]
end I6B
