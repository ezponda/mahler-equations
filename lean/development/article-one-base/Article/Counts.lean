import Solution
/-! Factorial-cleared counts. All budgets in a comparison have one common scale. -/
namespace Article.Counts
open Mixed

theorem lower (k n : Nat) : (n+1)^k ≤ boxCount k n := by
  induction k with
  | zero => simp [boxCount]
  | succ k ih =>
    rw [boxCount,Nat.pow_succ']
    exact Nat.mul_le_mul (by omega) ih

/-- The extra exponent in the column count absorbs any fixed row constant.
The input equality is the enumeration of all monomials through degree l. -/
theorem moreColumns {k l C rows cols : Nat}
    (size : boxCount (k+1) 0 * C ≤ l)
    (row : rows ≤ C * (l+1)^k)
    (col : boxCount (k+1) 0 * cols = boxCount (k+1) l) :
    rows < cols := by
  apply Nat.lt_of_mul_lt_mul_left (a := boxCount (k+1) 0)
  rw [col]
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ row
    _ = _ := (Nat.mul_assoc _ _ _).symm
    _ < (l+1) * (l+1)^k := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ = _ := Nat.pow_succ'.symm
    _ ≤ _ := lower _ _

/-- k = a+1, r = s+1. Includes a = 0. -/
theorem firstDescent {a s l C rows cols : Nat}
    (size : boxCount ((a+1)*(s+1)) 0 * C ≤ l)
    (row : rows ≤ C * (l+1)^((a+1)*s+a))
    (col : boxCount ((a+1)*(s+1)) 0 * cols = boxCount ((a+1)*(s+1)) l) :
    rows < cols := by
  rw [Nat.mul_succ,← Nat.add_assoc] at size col
  exact moreColumns size row col

/-- k = r+1, r = s+1. No private division is needed when r = 0. -/
theorem secondDescent {s l C rows cols : Nat}
    (size : boxCount ((s+1)*(s+1)) 0 * C ≤ l)
    (row : rows ≤ C * (l+1)^((s+2)*s))
    (col : boxCount ((s+1)*(s+1)) 0 * cols = boxCount ((s+1)*(s+1)) l) :
    rows < cols := by
  have eq : (s+1)*(s+1) = (s+2)*s + 1 := by
    rw [Nat.mul_succ, Nat.succ_mul (s+1) s]
    omega
  rw [eq] at size col
  exact moreColumns size row col

/-- Section 8.1. gain is a lower budget for all shifts per monomial,
cost the cofactor budget and err the overhead in the image bound. -/
theorem strictGain {t d u gain cost err : Nat} (hu : u ≤ d)
    (margin : cost * (t*u) + err*d < gain*d) :
    (cost+err)*boxCount t d < gain*boxCount t d + cost*boxCount t (d-u) := by
  have pos : 0 < boxCount t d := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (lower t d)
  have cut := Nat.mul_lt_mul_of_pos_right margin pos
  have defic := Nat.mul_le_mul_left cost (Solution.cofactorDeficit t d u hu)
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  rw [Nat.mul_add] at defic
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at cut defic ⊢
  omega

theorem collision {X Y : Type} (inputs : List X) (outputs : List Y) (f : X → Y)
    (distinct : inputs.Nodup) (cover : ∀ i ∈ inputs, f i ∈ outputs)
    (lt : outputs.length < inputs.length) :
    ∃ i ∈ inputs, ∃ j ∈ inputs, i ≠ j ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  have inj (xs : List X) (sub : xs ⊆ inputs) (hd : xs.Nodup) : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih (fun _ hm => sub (List.mem_cons_of_mem _ hm)) hd.2⟩
      intro hx
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
      exact h ⟨x,sub (by simp),y,sub (by simp [hy]),fun eq => hd.1 (eq ▸ hy),he.symm⟩
  have le := (inj inputs (fun _ hi => hi) distinct).length_le_of_subset (l₂ := outputs) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact cover x hx)
  rw [List.length_map] at le
  omega

/-- Log bounds have been multiplied by a common denominator and t!.
The scores count bits, so rounding losses must already be in err.
The fibre condition follows from injectivity of multiplication by R. -/
theorem auxiliary {P V Y : Type} (inputs : List (P × V)) (outputs : List Y)
    (f : P × V → Y) {d u t cost gain err scale : Nat}
    (hu : u ≤ d) (margin : cost * (t*u) + err*d < gain*d) (_hs : 0 < scale)
    (large : 2^(gain*boxCount t d + cost*boxCount t (d-u)) ≤ inputs.length^scale)
    (small : outputs.length^scale ≤ 2^((cost+err)*boxCount t d))
    (distinct : inputs.Nodup) (cover : ∀ i ∈ inputs, f i ∈ outputs)
    (fibre : ∀ i ∈ inputs, ∀ j ∈ inputs, i.1 = j.1 → f i = f j → i.2 = j.2) :
    ∃ i ∈ inputs, ∃ j ∈ inputs, i.1 ≠ j.1 ∧ f i = f j := by
  have lt : outputs.length < inputs.length := by
    have mid := Nat.pow_lt_pow_right (a := 2) (by decide) (strictGain hu margin)
    apply Nat.lt_of_not_ge
    intro bad
    have h := Nat.pow_le_pow_left bad scale
    omega
  obtain ⟨i,hi,j,hj,ne,eq⟩ := collision inputs outputs f distinct cover lt
  exact ⟨i,hi,j,hj,fun e => ne (Prod.ext e (fibre i hi j hj e eq)),eq⟩
end Article.Counts
