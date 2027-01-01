import Article.Phases
/-! Section 8.2. Finite uniform samples may repeat configurations.
All probability bounds are cleared integer inequalities. -/
namespace Article.Density
open Article.Phases Mixed
open Classical

variable {X Y : Type}
noncomputable def count (xs : List X) (p : X → Prop) : Nat :=
  (xs.filter (fun x => decide (p x))).length

theorem countCons (x : X) (xs : List X) (p : X → Prop) :
    count (x::xs) p = (if p x then 1 else 0) + count xs p := by
  by_cases h : p x <;> simp [count,h,Nat.add_comm]

theorem unionBound (xs : List X) (a b c : X → Prop)
    (h : ∀ x, a x → b x ∨ c x) : count xs a ≤ count xs b + count xs c := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    simp only [countCons]
    specialize h x
    split <;> split <;> split <;> grind

theorem anyBound (xs : List X) (ys : List Y) (p : X → Y → Prop)
    (s B : Nat) (h : ∀ y ∈ ys, s * count xs (fun x => p x y) ≤ B) :
    s * count xs (fun x => ∃ y ∈ ys, p x y) ≤ ys.length * B := by
  induction ys with
  | nil =>
    clear h
    induction xs <;> simp_all [count]
  | cons y ys ih =>
    have hy := h y (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    have m := Nat.mul_le_mul_left s (unionBound xs
      (fun x => ∃ z ∈ y::ys, p x z) (fun x => p x y) (fun x => ∃ z ∈ ys, p x z)
      (by simp))
    rw [Nat.mul_add] at m
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem doubleCount (xs : List X) (ys : List Y) (p : X → Y → Prop) :
    (xs.map (fun x => count ys (p x))).sum =
    (ys.map (fun y => count xs (fun x => p x y))).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => simp [count]
    | cons y ys h =>
      rw [List.map_cons,List.sum_cons,← h]
      simp [count]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil => simp [count]
    | cons y ys ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,countCons, countCons]
      omega

theorem averaging (xs : List X) (ys : List Y) (p : X → Y → Prop)
    (s : Nat) (hne : 0 < xs.length)
    (h : ∀ y ∈ ys, xs.length ≤ s * count xs (fun x => p x y)) :
    ∃ x ∈ xs, ys.length ≤ s * count ys (p x) := by
  have lower (zs : List Y) (hz : zs ⊆ ys) :
      zs.length * xs.length ≤ s * (zs.map (fun y => count xs (fun x => p x y))).sum := by
    induction zs with
    | nil => simp
    | cons y zs ih =>
      have hy := h y (hz (by simp))
      have ht := ih (fun _ hm => hz (List.mem_cons_of_mem _ hm))
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.succ_mul]
      omega
  apply Classical.byContradiction
  intro hn
  have upper (zs : List X) (hz : zs ⊆ xs) :
      s * (zs.map (fun x => count ys (p x))).sum + zs.length ≤ ys.length * zs.length := by
    induction zs with
    | nil => simp
    | cons x zs ih =>
      have hx : s * count ys (p x) < ys.length :=
        Nat.lt_of_not_ge (fun bad => hn ⟨x,hz (by simp),bad⟩)
      have ht := ih (fun _ hm => hz (List.mem_cons_of_mem _ hm))
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_succ]
      omega
  have le := lower ys (fun _ h => h)
  rw [← doubleCount] at le
  have := upper xs (fun _ h => h)
  omega

abbrev Sample := List Row
def High (z : Int) (d : Nat) (rs : Sample) (x : Int) :=
  z + 2 * (d : Int) ≤ score (rs.map Row.vote) x
def Pair (z : Int) (d : Nat) (rs : Sample) (x h : Int) :=
  High z d rs x ∧ z - 2 * (d : Int) ≤ score (rs.map Row.vote) (x+h)
def Margin (G d U L : Nat) (rs : Sample) (x : Int) :=
  ∀ h : Int, h.natAbs ≤ G → ∀ r ∈ rs, Safe r (x+h) (d * (U * L))

theorem densityAndGap {p q C b L U d G : Nat} {z : Int}
    (pp : 0 < p) (qq : 0 < q) (g : 0 < G)
    (trials : List Sample) (xs hs : List Int) (hne : 0 < trials.length)
    (distinct : xs.Nodup) (len : hs.length = 2*G)
    (cover : ∀ h : Int, h.natAbs ≤ G → h ≠ 0 → h ∈ hs)
    (spacing : ∀ rs ∈ trials, Spaced p q C b U rs)
    (high : ∀ x ∈ xs, 112 * trials.length ≤ 1000 * G * count trials (fun rs => High z d rs x))
    (loss : ∀ x ∈ xs, 1000 * G * count trials (fun rs => ¬ Margin G d U L rs x) ≤ 9 * trials.length)
    (pairs : ∀ x ∈ xs, ∀ h ∈ hs, 1000 * G * G * count trials (fun rs => Pair z d rs x h)
      ≤ 20 * trials.length) :
    ∃ E : List Int, E ⊆ xs ∧ E.Nodup ∧ xs.length ≤ 16 * G * E.length ∧
      ∀ x y a t, x ∈ E → y ∈ E → Shifts p q C b L d a → Shifts p q C b L d t →
        x+a ≠ y+t → G < (y+t-(x+a)).natAbs := by
  let chosen (rs : Sample) (x : Int) :=
    High z d rs x ∧ Margin G d U L rs x ∧ ¬ ∃ h ∈ hs, Pair z d rs x h
  have prob (x : Int) (hx : x ∈ xs) :
      trials.length ≤ 16 * G * count trials (fun rs => chosen rs x) := by
    have u := anyBound trials hs (fun rs h => Pair z d rs x h) _ _ (pairs x hx)
    rw [len,show 1000*G*G = G*(1000*G) by ac_rfl,Nat.mul_assoc,
      show 2*G*(20*trials.length) = G*(40*trials.length) by
        rw [show 40 = 2*20 by decide]; ac_rfl] at u
    have u' := Nat.le_of_mul_le_mul_left u g
    have b1 := unionBound trials (fun rs => High z d rs x)
      (fun rs => chosen rs x) (fun rs => ¬ Margin G d U L rs x ∨ ∃ h ∈ hs, Pair z d rs x h)
      (by unfold chosen; grind)
    have b2 := unionBound trials (fun rs => ¬ Margin G d U L rs x ∨ ∃ h ∈ hs, Pair z d rs x h)
      (fun rs => ¬ Margin G d U L rs x) (fun rs => ∃ h ∈ hs, Pair z d rs x h) (fun _ h => h)
    have m := Nat.mul_le_mul_left (1000*G) (Nat.le_trans b1 (Nat.add_le_add_left b2 _))
    have h1 := high x hx
    have h2 := loss x hx
    simp only [Nat.mul_add,Nat.mul_assoc] at m h1 h2 u' ⊢
    omega
  obtain ⟨rs,hr,he⟩ := averaging trials xs chosen (16*G) hne prob
  let E := xs.filter (fun x => decide (chosen rs x))
  have mem (x : Int) (h : x ∈ E) : chosen rs x := of_decide_eq_true (List.mem_filter.mp h).2
  have sub : E ⊆ xs := fun _ h => (List.mem_filter.mp h).1
  have heq : count xs (chosen rs) = E.length := by
    unfold E count
    congr 2
    funext x
    simp
  rw [heq] at he
  refine ⟨E,sub,distinct.filter _,he,?_⟩
  apply separation (E := fun x => x ∈ E) (z := z) pp qq (spacing rs hr)
  · exact fun x hx => (mem x hx).1
  · intro x hx h hh hn
    exact Int.lt_of_not_ge (fun bad => (mem x hx).2.2 ⟨h,cover h hh hn,(mem x hx).1,bad⟩)
  · exact fun x hx => (mem x hx).2.1
end Article.Density
