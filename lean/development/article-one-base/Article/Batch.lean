import Article.ShortShift

namespace Offset
open Article.Phases Article.Density Mixed
open Classical

def batch (U : Nat) (rs : Sample) := (trials (multipliers U) rs).flatMap sample

theorem swapSums {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => induction ys <;> simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at * <;> omega
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys <;> simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at * <;> omega

theorem flatSum {X Y : Type} (xs : List X) (f : X → List Y) (g : Y → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem batchCount (U : Nat) (r : Row) (rs : Sample) (p : Sample → Prop) :
    count (batch U (r::rs)) p =
    ((draw r U).map (fun s => count (batch U rs) (fun ts => p (s::ts)))).sum := by
  unfold batch draw
  rw [trials,flatCount,flatSum,flatSum]
  simp only [List.map_map,Function.comp_def,sample,cross,flatCount,countMap,withMultiplier,shifted]
  congr 2
  funext u
  apply swapSums

theorem countTrue {X : Type} (l : List X) : count l (fun _ => True) = l.length := by
  unfold count
  rw [List.filter_eq_self.mpr (by simp)]

theorem constSum {X : Type} (xs : List X) (n : Nat) :
    (xs.map (fun _ => n)).sum = xs.length*n := by
  induction xs with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih,Nat.add_comm]

theorem batchLength (U : Nat) (r : Row) (rs : Sample) :
    (batch U (r::rs)).length = (draw r U).length*(batch U rs).length := by
  rw [← countTrue,batchCount]
  simp only [countTrue,constSum]

theorem splitSum {X : Type} (l : List X) (g : X → Bool) (f : Bool → Nat) :
    (l.map (fun s => f (g s))).sum =
      count l (fun s => g s = true)*f true + count l (fun s => g s = false)*f false := by
  induction l with
  | nil => simp [count]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih,countCons,countCons]
    cases g i <;> simp only [if_true,if_false,Bool.false_eq_true,Bool.true_eq_false,
      Nat.add_mul,Nat.one_mul,Nat.zero_mul] <;> omega

theorem fourSum {X : Type} (l : List X) (g h : X → Bool) (f : Bool → Bool → Nat) :
    (l.map (fun s => f (g s) (h s))).sum =
      count l (fun s => g s = true ∧ h s = true)*f true true +
      count l (fun s => g s = true ∧ h s = false)*f true false +
      count l (fun s => g s = false ∧ h s = true)*f false true +
      count l (fun s => g s = false ∧ h s = false)*f false false := by
  induction l with
  | nil => simp [count]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih,countCons,countCons,countCons,countCons]
    cases g i <;> cases h i <;> simp only [if_true,if_false,Bool.false_eq_true,Bool.true_eq_false,
      and_self,and_true,and_false,Nat.add_mul,Nat.one_mul,Nat.zero_mul] <;> omega

def tail : Nat → Int → Nat
  | 0, z => if z ≤ 0 then 1 else 0
  | n+1, z => tail n (z-1) + tail n (z-(-1))

def atLeast (x z : Int) (ts : Sample) := z ≤ score (ts.map Row.vote) x

theorem batchTail (U : Nat) (rs : Sample) (hd : ∀ r ∈ rs, 0 < r.P*r.Q) (x z : Int) :
    2^rs.length * count (batch U rs) (atLeast x z) =
    (batch U rs).length * tail rs.length z := by
  induction rs generalizing z with
  | nil =>
    by_cases h : z ≤ 0 <;> simp [atLeast,batch,trials,sample,count,score,tail,h]
  | cons r rs ih =>
    have hp := hd r (by simp)
    specialize ih (fun s h => hd s (by simp [h]))
    let f := fun b : Bool => count (batch U rs) (atLeast x (z-(if b then 1 else -1)))
    have eq (s : Row) : count (batch U rs) (fun ts => atLeast x z (s::ts)) = f (s.vote x) := by
      unfold f
      congr 1
      funext ts
      simp only [atLeast,List.map_cons,score]
      exact propext (by omega)
    rw [batchCount,batchLength,List.length_cons,tail,Nat.pow_succ]
    simp only [eq]
    rw [splitSum (draw r U) (fun s => s.vote x) f,drawFair r hp,drawFair r hp,drawLength]
    simp only [f,if_true,Bool.false_eq_true,if_false]
    rw [← Nat.mul_add,show 2^rs.length*2*(U*(r.P*r.Q)*
      (count (batch U rs) (atLeast x (z-1))+count (batch U rs) (atLeast x (z- -1)))) =
      U*(2*(r.P*r.Q))*(2^rs.length*
      (count (batch U rs) (atLeast x (z-1))+count (batch U rs) (atLeast x (z- -1)))) by ac_rfl,
      Nat.mul_add (2^rs.length),ih,ih,← Nat.mul_add,Nat.mul_assoc]
    ac_rfl

def both (x h z w : Int) (ts : Sample) := atLeast x z ts ∧ atLeast (x+h) w ts

theorem batchJoint {M : Nat} (hm : 0 < M) (rs : Sample)
    (hd : ∀ r ∈ rs, 0 < r.P*r.Q) (ha : ∀ r ∈ rs, Admissible M (r.P*r.Q) (r.A*r.Q))
    (x h : Int) (nz : h ≠ 0) (hh : h.natAbs ≤ M^2) (z w : Int) :
    (4*M)^rs.length * count (batch (M^44) rs) (both x h z w) ≤
    (M+10)^rs.length * (batch (M^44) rs).length * (tail rs.length z * tail rs.length w) := by
  induction rs generalizing z w with
  | nil =>
    by_cases hz : z ≤ 0 <;> by_cases hw : w ≤ 0 <;>
      simp [both,atLeast,batch,trials,sample,count,score,tail,hz,hw]
  | cons r rs ih =>
    have hp := rowBound r hm (hd r (by simp)) (ha r (by simp)) x h nz hh
    specialize ih (fun s t => hd s (by simp [t])) (fun s t => ha s (by simp [t]))
    let rows := draw r (M^44)
    let rest := batch (M^44) rs
    let mask (a b : Bool) := count rows (fun s => s.vote x = a ∧ s.vote (x+h) = b)
    let f (a b : Bool) := count rest
      (both x h (z-(if a then 1 else -1)) (w-(if b then 1 else -1)))
    have eq (s : Row) : count rest (fun ts => both x h z w (s::ts)) =
        f (s.vote x) (s.vote (x+h)) := by
      unfold f
      congr 1
      funext ts
      simp only [both,atLeast,List.map_cons,score]
      exact propext (by omega)
    have step (a b : Bool) :
        (4*M)^(rs.length+1) * (mask a b * f a b) ≤
        (M+10)^(rs.length+1) * (rows.length * rest.length) *
          (tail rs.length (z-(if a then 1 else -1))*tail rs.length (w-(if b then 1 else -1))) := by
      rw [Nat.pow_succ,Nat.pow_succ]
      have k := Nat.mul_le_mul (hp a b)
        (ih (z-(if a then 1 else -1)) (w-(if b then 1 else -1)))
      apply Nat.le_trans _ (Nat.le_trans k _)
      · unfold mask f rows rest
        exact Nat.le_of_eq (by ac_rfl)
      · unfold rows rest
        exact Nat.le_of_eq (by ac_rfl)
    rw [batchCount,batchLength,List.length_cons,tail,tail]
    change (4*M)^(rs.length+1) *
      (rows.map (fun s => count rest (fun ts => both x h z w (s::ts)))).sum ≤ _
    simp only [eq]
    rw [fourSum rows (fun s => s.vote x) (fun s => s.vote (x+h)) f,
      Nat.mul_add,Nat.mul_add,Nat.mul_add]
    have k := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (step true true) (step true false)) (step false true)) (step false false)
    apply Nat.le_trans k
    simp only [rows,rest,if_true,Bool.false_eq_true,if_false]
    rw [Nat.add_mul (tail _ _),Nat.mul_add (tail _ _),Nat.mul_add (tail _ _)]
    simp only [Nat.mul_add,Nat.add_assoc,Nat.le_refl]
end Offset
