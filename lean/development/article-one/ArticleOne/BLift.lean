import ArticleOne.BNodes
noncomputable section
namespace I6B
open ArticleI
variable {S : Alphabet} {M b D n m : ℕ} {e : S → ℕ}

theorem enlarged (norm : Normal S M e) (hs : Bases S) (g : S) (r : ℕ) :
    Normal S (M*g.val^r) (Function.update e g (e g+r)) := by
  intro i
  obtain ⟨N,E,C⟩ := norm i
  by_cases h : i = g
  · subst i
    rw [Function.update_self]
    exact ⟨N,by rw [E,pow_add]; ring,C⟩
  rw [Function.update_of_ne h]
  exact ⟨N*g.val^r,by rw [E,mul_assoc],C.mul_right ((hs.cop h).pow_right _)⟩

theorem pow_div (norm : Normal S M e) (g : S) (r : ℕ) :
    g.val^(e g+r) ∣ M*g.val^r := by
  obtain ⟨N,E,_⟩ := norm g
  rw [pow_add,E]
  exact Nat.mul_dvd_mul (dvd_mul_right _ _) dvd_rfl

theorem paired (hs : Bases S) (norm : Normal S M e) (g : S) (hn : 0 < n)
    (hm : 0 < m) (q : n ≡ m [MOD M]) (same : ν n g = ν m g)
    {r : ℕ} :
    Allowed (Function.update e g (e g+r)) (ν n) (ν m) := by
  intro i
  by_cases h : i = g
  · subst i; rw [same]
  rw [Function.update_of_ne h]
  exact congrFun (corner_eq hs norm hn hm q) i

theorem lift_pair (a : Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) (hn : 0 < n) (hm : 0 < m) (q : n ≡ m [MOD M]) (same : ν n g = ν m g)
    {B : ℕ} (low : ν n g < e g + B) (r u : ℕ) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x ≡ n + M*g.val^B*u [MOD M*g.val^r] ∧
      y ≡ n + M*g.val^B*u [MOD M*g.val^r] ∧
      (ν x : S → ℕ) = ν n ∧ (ν y : S → ℕ) = ν m := by
  let t := n + M*g.val^B*u
  have ht : 0 < t := Nat.add_pos_left hn _
  have E : t ≡ n [MOD M*g.val^B] := by simp [Nat.ModEq,t]
  have F := E.of_dvd (dvd_mul_right _ _)
  have G : ν n g = ν t g := frozen (hs.gt g) hn ht
    (E.symm.of_dvd (pow_div norm g B)) low
  let L := M*g.val^r
  have pl : 0 < L := Nat.mul_pos a.indexPos (pow_pos (lt_trans Nat.zero_lt_one (hs.gt g)) _)
  have norm' := enlarged norm hs g r
  obtain ⟨x,p,xq,xv,_⟩ := realize (a.refineMod pl) hs norm' ht (ν n)
    (paired hs norm g hn ht F.symm G)
  obtain ⟨y,p',yq,yv,_⟩ := realize (a.refineMod pl) hs norm' ht (ν m)
    (paired hs norm g hm ht (q.symm.trans F.symm) (same.symm.trans G))
  exact ⟨x,y,p,p',xq,yq,xv,yv⟩

variable {k : ℕ}

def phaseSum (a : Fin k → Weight S M b D) (z : K) (n : ℕ) :=
  ∑ j : Fin k, phase z (j.val+1) n * (a j).seq n

theorem phase_period (a : Fin k → Weight S M b D) (hs : Bases S) (norm : Normal S M e)
    (g : S) (hm : 0 < M) (hb : 0 < b) (r : ℕ) {z : K} (p : z^(g.val^(e g+r)) = 1)
    (hp : Periodic (phaseSum a z)) : HasPeriod (M*g.val^r) (phaseSum a z) := by
  have hl := Nat.mul_pos hm (pow_pos (lt_trans Nat.zero_lt_one (hs.gt g)) r)
  choose A H using fun i : Fin k =>
    rotate_less (a i) hs g hl (dvd_mul_right _ _) (pow_div norm g r) p (i.val+1)
  have eq : phaseSum a z = (combine A hl hb (fun _ => 1)).seq := by
    funext x
    simp [phaseSum,combine_seq,H]
  rw [eq] at hp ⊢
  obtain ⟨hs',norm'⟩ := smaller hs norm g r
  exact (test13A _ hs' norm').2.2.mp hp
end I6B
