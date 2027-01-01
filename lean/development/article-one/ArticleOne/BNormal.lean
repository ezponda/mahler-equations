import ArticleOne.BWeights
noncomputable section
namespace I6B
open ArticleI
variable {S : Alphabet} {M b D : ℕ}

def Normal (S : Alphabet) (M : ℕ) (e : S → ℕ) :=
  ∀ g : S, ∃ N, M = g.val ^ e g * N ∧ g.val.Coprime N

theorem strip (G T : ℕ) (ht : 0 < T) :
    ∃ N r : ℕ, 0 < N ∧ N ≤ T ∧ G.Coprime N ∧ 2^r ≤ T ∧ T ∣ G^r*N := by
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases hc : G.Coprime T
    · exact ⟨T,0,ht,le_rfl,hc,by simpa using (show 1 ≤ T from ht),by simp⟩
    let d := G.gcd T
    have hd : 1 < d := by
      have hp : 0 < d := Nat.gcd_pos_of_pos_right G ht
      change d ≠ 1 at hc
      omega
    obtain ⟨t,he⟩ := Nat.gcd_dvd_right G T
    change T = d*t at he
    have ht' : 0 < t := Nat.pos_of_mul_pos_left (he ▸ ht : 0 < d*t)
    have lt : t < T := by
      calc
        t = 1*t := by simp
        _ < d*t := Nat.mul_lt_mul_of_pos_right hd ht'
        _ = T := he.symm
    obtain ⟨N,r,p,l,c,u,v⟩ := ih t lt ht'
    refine ⟨N,r+1,p,l.trans lt.le,c,?_,?_⟩
    · rw [pow_succ',he]
      exact Nat.mul_le_mul hd u
    · rw [pow_succ',mul_assoc]
      exact he ▸ Nat.mul_dvd_mul (Nat.gcd_dvd_left G T) v

def prodBase (S : Alphabet) := ∏ g : S, g.val

theorem normalize (hs : Bases S) (hm : 0 < M) :
    ∃ L r : ℕ, 0 < L ∧ M ∣ L ∧ Normal S L (fun _ => r) ∧ r ≤ Nat.log 2 M ∧
      L ≤ M * prodBase S ^ Nat.log 2 M := by
  classical
  obtain ⟨N,r,np,l,c,u,v⟩ := strip (prodBase S) M hm
  have hr := Nat.le_log_of_pow_le (by decide : 1 < 2) u
  have gp : 0 < prodBase S := Finset.prod_pos fun i _ => lt_trans Nat.zero_lt_one (hs.gt i)
  refine ⟨prodBase S ^ r * N,r,by positivity,v,?_,hr,?_⟩
  · intro g
    let U := Finset.univ.erase g
    refine ⟨(∏ i ∈ U, i.val ^ r)*N,?_,?_⟩
    · unfold prodBase
      rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g), mul_assoc]
    · apply Nat.Coprime.mul_right
      · exact Nat.Coprime.prod_right fun i hi =>
          (hs.cop (Finset.mem_erase.mp hi).1.symm).pow_right _
      · exact c.of_dvd_left (Finset.dvd_prod_of_mem (fun i : S => i.val) (Finset.mem_univ g))
  · rw [mul_comm]
    exact Nat.mul_le_mul l (Nat.pow_le_pow_right (Finset.prod_pos
      (fun i _ => lt_trans Nat.zero_lt_one (hs.gt i))) hr)

def Weight.refineMod (a : Weight S M b D) {L : ℕ} (hl : 0 < L) : Weight S L b D :=
  ⟨hl,a.maskPos,fun r => a.A ⟨r.val % M,Nat.mod_lt _ a.indexPos⟩,fun _ _ => a.bound _ _⟩

theorem Weight.refine_seq (a : Weight S M b D) {L : ℕ} (hl : 0 < L) (h : M ∣ L) :
    (a.refineMod hl).seq = a.seq := by
  funext n
  simp [Weight.seq,refineMod,Nat.mod_mod_of_dvd _ h]
end I6B
