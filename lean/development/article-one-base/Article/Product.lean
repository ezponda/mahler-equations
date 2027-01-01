import Article.Offset

namespace Offset
open Article.Phases Article.Density
open Classical

theorem countAppend {X : Type} (xs ys : List X) (p : X → Prop) :
    count (xs++ys) p = count xs p + count ys p := by
  simp [count,List.filter_append]

theorem countMap {X Y : Type} (xs : List X) (f : X → Y) (p : Y → Prop) :
    count (xs.map f) p = count xs (fun x => p (f x)) := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih => simp only [List.map_cons,countCons,ih]

theorem countUpper {X : Type} (xs : List X) (p : X → Prop) : count xs p ≤ xs.length :=
  List.length_filter_le _ _

def cross (r : Row) (is : List Nat) (ts : List Sample) : List Sample :=
  is.flatMap (fun i => ts.map (fun rs => shifted r i :: rs))

theorem crossLen (r : Row) (is : List Nat) (ts : List Sample) :
    (cross r is ts).length = is.length * ts.length := by
  induction is with
  | nil => simp [cross]
  | cons i l ih =>
    unfold cross at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def fail (x : Int) (R : Nat) (rs : Sample) := ∃ r ∈ rs, ¬ Safe r x R

theorem crossBound (r : Row) (is : List Nat) (ts : List Sample) (x : Int) (R : Nat) :
    count (cross r is ts) (fail x R) ≤
      count is (fun i => ¬ Safe (shifted r i) x R) * ts.length +
      is.length * count ts (fail x R) := by
  induction is with
  | nil => simp [cross,count]
  | cons i l ih =>
    unfold cross at *
    rw [List.flatMap_cons,countAppend,countMap,countCons,List.length_cons,Nat.succ_mul,Nat.add_mul]
    by_cases h : Safe (shifted r i) x R
    · have eq : (fun rs => fail x R (shifted r i :: rs)) = fail x R := by
        funext rs
        simp [fail,h]
      rw [eq,if_neg (not_not.mpr h),Nat.zero_mul]
      omega
    · rw [if_pos h,Nat.one_mul]
      apply Nat.le_trans (Nat.add_le_add (countUpper _ _) ih)
      omega

def sample : Sample → List Sample
  | [] => [[]]
  | r :: rs => cross r (List.range (2*(r.P*r.Q))) (sample rs)

theorem sampleBound (rs : Sample) (x : Int) (R B : Nat)
    (bp : 0 < B) (big : ∀ r ∈ rs, B ≤ r.P*r.Q) :
    B * count (sample rs) (fail x R) ≤ rs.length * (4*R) * (sample rs).length := by
  induction rs with
  | nil => simp [sample,count,fail]
  | cons r rs ih =>
    have h := big r (by simp)
    specialize ih (fun s hs => big s (List.mem_cons_of_mem _ hs))
    rw [sample,crossLen,List.length_range,List.length_cons]
    have m := crossBound r (List.range (2*(r.P*r.Q))) (sample rs) x R
    rw [List.length_range] at m
    apply Nat.le_trans (Nat.mul_le_mul_left B m)
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.add_comm (_ * (4*R) * _) (4*R * _)]
    apply Nat.add_le_add
    · have t := Nat.mul_le_mul_right (sample rs).length
        (Nat.mul_le_mul h (offsetLoss r x R (by omega)))
      rw [show 8*R = 2*(4*R) by omega] at t
      apply Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm)
      exact Nat.le_trans t (Nat.le_of_eq (by ac_rfl))
    · have t := Nat.mul_le_mul_left (2*(r.P*r.Q)) ih
      apply Nat.le_trans (Nat.le_of_eq (Nat.mul_left_comm _ _ _))
      exact Nat.le_trans t (Nat.le_of_eq (by ac_rfl))

theorem sampleNonempty (rs : Sample) (pos : ∀ r ∈ rs, 0 < r.P*r.Q) :
    0 < (sample rs).length := by
  induction rs with
  | nil => simp [sample]
  | cons r rs ih =>
    rw [sample,crossLen,List.length_range]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (pos r (by simp)))
      (ih (fun s hs => pos s (by simp [hs])))

/-- The loss premise of Density.densityAndGap, pointwise in x and in
every fixed choice of row multipliers. -/
theorem marginBound (rs : Sample) (x : Int) (G d U L B : Nat)
    (bp : 0 < B) (big : ∀ r ∈ rs, B ≤ r.P*r.Q)
    (hs : List Int) (cover : ∀ h : Int, h.natAbs ≤ G → h ∈ hs)
    (budget : 1000*G*(hs.length*(rs.length*(4*(d*(U*L))))) ≤ 9*B) :
    1000*G*count (sample rs) (fun s => ¬Margin G d U L s x) ≤ 9*(sample rs).length := by
  let R := d*(U*L)
  have bound := anyBound (sample rs) hs (fun s h => fail (x+h) R s)
    B (rs.length*(4*R)*(sample rs).length) (fun h _ => sampleBound rs (x+h) R B bp big)
  let a := fun s => ¬Margin G d U L s x
  let b := fun s => ∃ h ∈ hs, fail (x+h) R s
  have inc : ∀ s, a s → b s ∨ False := by
    intro s w
    left
    apply Classical.byContradiction
    intro hn
    apply w
    intro h hh r hr
    exact Classical.byContradiction (fun u => hn ⟨h,cover h hh,r,hr,u⟩)
  have sub := unionBound (sample rs) a b (fun _ => False) inc
  have nil : count (sample rs) (fun _ => False) = 0 := by simp [count]
  rw [nil,Nat.add_zero] at sub
  have t := Nat.le_trans (Nat.mul_le_mul_left B sub) bound
  apply Nat.le_of_mul_le_mul_left _ bp
  rw [Nat.mul_left_comm B]
  apply Nat.le_trans (Nat.mul_le_mul_left (1000*G) t)
  have cost := Nat.mul_le_mul_right (sample rs).length budget
  unfold R
  simp only [Nat.mul_assoc] at cost ⊢
  rw [Nat.mul_left_comm B 9]
  exact cost

end Offset

namespace Offset
open Article.Phases Article.Density

/-- Concatenation covers arbitrary lists of multiplier choices, including repetitions. -/
theorem allMargins (choices : List Sample) (x : Int) (G d U L B : Nat)
    (bp : 0 < B) (big : ∀ rs ∈ choices, ∀ r ∈ rs, B ≤ r.P*r.Q)
    (hs : List Int) (cover : ∀ h : Int, h.natAbs ≤ G → h ∈ hs)
    (budget : ∀ rs ∈ choices, 1000*G*(hs.length*(rs.length*(4*(d*(U*L))))) ≤ 9*B) :
    1000*G*count (choices.flatMap sample) (fun s => ¬Margin G d U L s x) ≤
      9*(choices.flatMap sample).length := by
  induction choices with
  | nil => simp [count]
  | cons r rs ih =>
    rw [List.flatMap_cons, countAppend,List.length_append,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (marginBound r x G d U L B bp (big r (by simp)) hs cover
      (budget r (by simp))) (ih (fun s h => big s (by simp [h])) (fun s h => budget s (by simp [h])))

end Offset

namespace Offset
open Article.Phases Article.Density Mixed

/-- Apply the exact loss bound to the previously checked separation theorem.
The high-score and two-site bounds remain explicit hypotheses. -/
theorem conditionalGap {p q C b L U d G B : Nat} {z : Int}
    (pp : 0 < p) (qq : 0 < q) (g : 0 < G)
    (choices : List Sample) (xs hs : List Int)
    (present : choices ≠ [])
    (distinct : xs.Nodup) (len : hs.length = 2*G)
    (cover : ∀ h : Int, h.natAbs ≤ G → h ≠ 0 → h ∈ hs)
    (bp : 0 < B) (big : ∀ rs ∈ choices, ∀ r ∈ rs, B ≤ r.P*r.Q)
    (budget : ∀ rs ∈ choices, 1000*G*((2*G+1)*(rs.length*(4*(d*(U*L))))) ≤ 9*B)
    (spacing : ∀ rs ∈ choices.flatMap sample, Spaced p q C b U rs)
    (high : ∀ x ∈ xs, 112 * (choices.flatMap sample).length ≤
      1000 * G * count (choices.flatMap sample) (fun rs => High z d rs x))
    (pairs : ∀ x ∈ xs, ∀ h ∈ hs, 1000 * G * G *
      count (choices.flatMap sample) (fun rs => Pair z d rs x h)
      ≤ 20 * (choices.flatMap sample).length) :
    ∃ E : List Int, E ⊆ xs ∧ E.Nodup ∧ xs.length ≤ 16 * G * E.length ∧
      ∀ x y a t, x ∈ E → y ∈ E → Shifts p q C b L d a → Shifts p q C b L d t →
        x+a ≠ y+t → G < (y+t-(x+a)).natAbs := by
  have hne : 0 < (choices.flatMap sample).length := by
    cases choices with
    | nil => contradiction
    | cons r rs =>
      have h := sampleNonempty r (fun u hu => Nat.lt_of_lt_of_le bp (big r (by simp) u hu))
      rw [List.flatMap_cons,List.length_append]
      omega
  apply densityAndGap pp qq g _ xs hs hne distinct len cover spacing high _ pairs
  intro x _
  apply allMargins choices x G d U L B bp big (0::hs)
  · intro j hj
    by_cases hjz : j = 0
    · simp [hjz]
    · exact List.mem_cons_of_mem _ (cover j hj hjz)
  · rw [List.length_cons,len]
    exact budget
end Offset
