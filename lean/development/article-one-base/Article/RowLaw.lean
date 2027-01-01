import Article.Correlation

namespace Offset
open Article.Phases Article.Density

theorem shiftAverage (f : Nat → Nat) (U t D R : Nat)
    (bound : ∀ i, f i ≤ 2*D) (flip : ∀ i, f i + f (t+i) ≤ D+4*R) :
    2*((List.range U).map f).sum ≤ U*(D+4*R)+t*(2*D) := by
  have pair (l : List Nat) : (l.map f).sum + (l.map (fun i => f (t+i))).sum ≤
      l.length*(D+4*R) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      have := flip i
      omega
  have part (l : List Nat) : (l.map f).sum ≤ l.length*(2*D) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      have := bound i
      omega
  have a := pair (List.range U)
  have b := part (List.range t)
  rw [List.length_range] at a b
  have e := congrArg (fun n => ((List.range n).map f).sum) (Nat.add_comm U t)
  simp only [List.range_add,List.map_append,List.map_map,List.sum_append,Function.comp_def] at e
  omega

theorem flatCount {X Y : Type} (l : List X) (f : X → List Y) (p : Y → Prop) :
    count (l.flatMap f) p = (l.map (fun i => count (f i) p)).sum := by
  induction l with
  | nil => simp [count]
  | cons i l ih => rw [List.flatMap_cons,countAppend,List.map_cons,List.sum_cons,ih]

def multipliers (U : Nat) := (List.range U).map Nat.succ

def draw (r : Row) (U : Nat) : List Row :=
  (multipliers U).flatMap (fun u =>
    (List.range (2*(r.P*r.Q))).map (shifted (withMultiplier r u)))

theorem drawLength (r : Row) (U : Nat) :
    (draw r U).length = U*(2*(r.P*r.Q)) := by
  unfold draw multipliers
  induction U with
  | zero => simp
  | succ U ih =>
    rw [List.range_succ,List.map_append,List.flatMap_append,List.length_append,ih,Nat.succ_mul]
    simp [Nat.add_mul]

theorem voteAsWave (r : Row) (i : Nat) (x : Int) :
    (shifted r i).vote x = wave (r.P*r.Q) (i+2*(r.rate*x)) := by
  unfold wave
  rw [Int.natCast_mul]
  rfl

theorem drawFair (r : Row) (hd : 0 < r.P*r.Q) (U : Nat) (x : Int) (a : Bool) :
    count (draw r U) (fun s => s.vote x = a) = U*(r.P*r.Q) := by
  have eq (u : Nat) :
      count ((List.range (2*(r.P*r.Q))).map (shifted (withMultiplier r u)))
        (fun s => s.vote x = a) = r.P*r.Q := by
    rw [countMap]
    simpa only [voteAsWave,withMultiplier] using
      fair hd (2*((withMultiplier r u).rate*x)) a
  rw [draw,flatCount]
  simp only [eq,multipliers]
  induction U with
  | zero => simp
  | succ U ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,ih,Nat.succ_mul]
    simp

def nearHalf (D : Nat) (v : Int) (t R : Nat) :=
  ∃ k e : Int, e.natAbs ≤ R ∧ (t:Int)*v = D+e+k*(2*(D:Int))

theorem drawPair (r : Row) (hd : 0 < r.P*r.Q) (U : Nat) (x h : Int) (a b : Bool)
    (t R : Nat) (hs : nearHalf (r.P*r.Q) (2*(r.A*r.Q*h)) t R) :
    2*count (draw r U) (fun s => s.vote x = a ∧ s.vote (x+h) = b) ≤
      U*(r.P*r.Q+4*R)+t*(2*(r.P*r.Q)) := by
  let v := 2*(r.A*r.Q*h)
  let f (i : Nat) := joint (r.P*r.Q) a b 0 ((i.succ:Int)*v)
  have eq (i : Nat) :
      count ((List.range (2*(r.P*r.Q))).map (shifted (withMultiplier r i.succ)))
        (fun s => s.vote x = a ∧ s.vote (x+h) = b) = f i := by
    let s := withMultiplier r i.succ
    have e : 2*(s.rate*(x+h)) - 2*(s.rate*x) = (i.succ:Int)*v := by
      rw [Int.mul_add,Int.mul_add,Int.add_comm (2*(s.rate*x)),Int.add_sub_cancel]
      unfold s withMultiplier Row.rate v
      dsimp
      ac_rfl
    unfold f
    rw [← e,← recenter hd,countMap]
    simp only [s,voteAsWave,withMultiplier,joint]
  rw [draw,flatCount,multipliers,List.map_map]
  simp only [Function.comp_def,eq]
  apply shiftAverage
  · intro i
    exact Nat.le_trans (countUpper _ _) (Nat.le_of_eq List.length_range)
  · intro i
    obtain ⟨k,e,he,ht⟩ := hs
    apply jointShift hd a b _ _ k e he
    rw [show (t+i).succ = t+i.succ by omega,Int.natCast_add,Int.add_mul]
    change (t:Int)*v = _ at ht
    omega
end Offset
