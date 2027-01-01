import ArticleOne.BLift
noncomputable section
namespace I6B
open ArticleI
variable {S : Alphabet} {M b D n m k : ℕ} {e : S → ℕ}

theorem line_model (a : Weight S M b D) (n : ℕ) (g : S) (s : ℕ) :
    ∃ P : Polynomial K, P.natDegree ≤ D ∧ ∀ u : ℕ, u ≡ s [MOD b] →
      P.eval (u : K) = a.read n (Function.update (ν n) g u) := by
  let v : S → ℕ := ν n
  let P := a.A ⟨n%M,Nat.mod_lt _ a.indexPos⟩
    (fun i => ⟨Function.update v g s i % b,Nat.mod_lt _ a.maskPos⟩)
  refine ⟨line P v g,(line_deg P v g).trans (a.bound _ _),?_⟩
  intro u hu
  rw [line_eval]
  unfold Weight.read P v
  congr 2
  funext i
  apply Fin.ext
  by_cases hi : i = g
  · subst i; simp only [Function.update_self]; exact hu.symm
  · simp only [Function.update_of_ne hi]

theorem extend_dep (a : Weight S M b D) (hs : Bases S) (norm : Normal S M e) (g : S)
    (test : ∀ n m, 0 < n → 0 < m → n ≡ m [MOD M] → ν n g = ν m g →
      ν n g < e g + b*(D+1) → a.seq n = a.seq m) : Depends a g := by
  intro n m hn hm q same
  by_cases low : ν n g < e g + b*(D+1)
  · exact test n m hn hm q same low
  let s := ν n g
  let t := e g + (s-e g)%b
  have ht : t ≡ s [MOD b] := by
    unfold t
    conv => rhs; rw [← Nat.add_sub_of_le (show e g ≤ s by unfold s; omega)]
    exact Nat.ModEq.add_left _ (by simp [Nat.ModEq])
  obtain ⟨P,dp,ep⟩ := line_model a n g s
  obtain ⟨R,dr,er⟩ := line_model a m g s
  obtain ⟨f,_,H,_⟩ := vary hs norm hn g (by omega) (T := 1) (by decide)
  obtain ⟨f',_,H',_⟩ := vary hs norm hm g (by omega) (T := 1) (by decide)
  have E : P = R := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := fun j : ℕ => ((t+b*j : ℕ) : K))
      (Finset.range (D+1))
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left a.maskPos
        (Nat.add_left_cancel (Nat.cast_injective (R := K) eq))
    · apply Polynomial.degree_le_natDegree.trans_lt
      rw [Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le dp
    · apply Polynomial.degree_le_natDegree.trans_lt
      rw [Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le dr
    intro j hj
    have Hs : t+b*j ≡ s [MOD b] := Nat.ModEq.trans (by simp [Nat.ModEq]) ht
    have L : e g ≤ t+b*j := by unfold t; omega
    obtain ⟨p,r,z⟩ := H _ L
    obtain ⟨p',r',z'⟩ := H' _ L
    rw [ep _ Hs,er _ Hs,← z,← z',← a.residue r,← a.residue r',← a.at_pos p,← a.at_pos p']
    apply test _ _ p p' ((r.trans q).trans r'.symm)
    · rw [z,z',Function.update_self,Function.update_self]
    rw [z,Function.update_self,Nat.mul_succ]
    have := Nat.mod_lt (s-e g) a.maskPos
    have := Nat.mul_le_mul_left b (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    unfold t
    omega
  have Hs := (ep s (Nat.ModEq.refl _)).symm.trans
    ((congrArg (fun p : Polynomial K => p.eval (s : K)) E).trans (er s (Nat.ModEq.refl _)))
  unfold s at Hs
  rw [Function.update_eq_self,same,Function.update_eq_self,← a.at_pos hn,← a.at_pos hm] at Hs
  exact Hs

theorem separate (a : Fin k → Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) {l : ℕ} (size : k+1 ≤ g.val^l) {z : K}
    (root : IsPrimitiveRoot z (g.val^(e g+(b*(D+1)+l))))
    (hp : Periodic (phaseSum a z)) : ∀ j, Depends (a j) g := by
  intro j
  apply extend_dep (a j) hs norm g
  intro n m hn hm q same low
  let B := b*(D+1)
  let r := B+l
  let L := M*g.val^r
  have gp := lt_trans Nat.zero_lt_one (hs.gt g)
  have per := phase_period a hs norm g (a j).indexPos (a j).maskPos r root.pow_eq_one hp
  obtain ⟨N,E,C⟩ := norm g
  have inj := node_injective (n := n) (root.ne_zero (pow_ne_zero _ gp.ne'))
    (step_root gp E C root) size
  apply sub_eq_zero.mp
  apply nodes _ inj (fun i => (a i).seq n - (a i).seq m) _ j
  intro u
  let t := n+M*g.val^B*u.val
  obtain ⟨x,y,px,py,ex,ey,vx,vy⟩ := lift_pair (a j) hs norm g hn hm q same low r u.val
  have qx : x ≡ n [MOD M] :=
    (ex.of_dvd (dvd_mul_right _ _)).trans (by simp [Nat.ModEq,Nat.mul_assoc])
  have qy : y ≡ m [MOD M] := ((ey.trans ex.symm).of_dvd (dvd_mul_right _ _)).trans (qx.trans q)
  have val (i : Fin k) : (a i).seq x = (a i).seq n := by
    rw [(a i).at_pos px,(a i).at_pos hn,(a i).residue qx,vx]
  have val' (i : Fin k) : (a i).seq y = (a i).seq m := by
    rw [(a i).at_pos py,(a i).at_pos hm,(a i).residue qy,vy]
  have eq := sub_eq_zero.mpr (per x y px py (ex.trans ey.symm))
  unfold phaseSum at eq
  rw [← Finset.sum_sub_distrib] at eq
  refine Eq.trans (Finset.sum_congr rfl ?_) eq
  intro i _
  rw [val,val',phase_eq _ root.pow_eq_one (ex.of_dvd (pow_div norm g r)),
    phase_eq _ root.pow_eq_one (ey.of_dvd (pow_div norm g r)),mul_sub]
  unfold phase
  rw [← pow_mul,Nat.mul_comm _ (i.val+1)]
end I6B
