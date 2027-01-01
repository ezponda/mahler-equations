import Article.Batch

/-! Integer binomial tails. The success index k corresponds to score
2k-n. The mass recurrence is proved without factorial quotients. -/
namespace Offset

def mass : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => mass n k + mass n (k+1)

def upper (n k : Nat) := tail n (2*(k:Int)-n)

theorem tailAll (n : Nat) (z : Int) (h : z ≤ -(n:Int)) : tail n z = 2^n := by
  induction n generalizing z with
  | zero => simp [tail,show z ≤ 0 by omega]
  | succ n ih =>
    rw [tail,ih _ (by omega),ih _ (by omega),Nat.pow_succ,Nat.mul_two]

theorem upperZero (n : Nat) : upper n 0 = 2^n := tailAll n _ (by omega)

theorem upperStep (n k : Nat) :
    upper (n+1) (k+1) = upper n k + upper n (k+1) := by
  unfold upper
  rw [tail]
  congr 2 <;> omega

theorem upperSplit (n k : Nat) : upper n k = mass n k + upper n (k+1) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [upper,tail,mass] <;> split <;> split <;> omega
  | succ n ih =>
    cases k with
    | zero =>
      rw [upperZero,Nat.pow_succ,upperStep,mass]
      have h := ih 0
      have g : mass n 0 = 1 := by cases n <;> rfl
      rw [upperZero,g] at h
      rw [upperZero]
      omega
    | succ k =>
      rw [upperStep,upperStep,mass]
      have := ih k
      have := ih (k+1)
      omega

theorem upperMono {i j : Nat} (n : Nat) (h : i ≤ j) : upper n j ≤ upper n i := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k h ih =>
    change upper n (k+1) ≤ _
    have := upperSplit n k
    omega

theorem massRatio (n k : Nat) :
    (k+1)*mass n (k+1) + k*mass n k = n*mass n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [mass]
  | succ n ih =>
    cases k with
    | zero =>
      have g : mass n 0 = 1 := by cases n <;> rfl
      have h := ih 0
      simp [g] at h
      simp [mass,h,g,Nat.add_comm]
    | succ k =>
      rw [mass,mass]
      have a := ih k
      have b := ih (k+1)
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at a b ⊢
      omega

theorem upperVanish {n k : Nat} (h : n < k) : upper n k = 0 := by
  induction n generalizing k with
  | zero => simp [upper,tail]; omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [upperStep,ih (by omega),ih (by omega)]

theorem decay {n b a : Nat}
    (ratio : ∀ i ≥ b, (a+1)*n ≤ (a+1)*i+a*(i+1)) (j : Nat) (hj : b ≤ j) :
    (a+1)*upper n (j+1) ≤ a*upper n j := by
  suffices ∀ l k : Nat, n < k+l → b ≤ k → (a+1)*upper n (k+1) ≤ a*upper n k from
    this (n+1) j (by omega) hj
  intro l
  induction l with
  | zero =>
    intro k h _
    rw [upperVanish (by omega : n < k+1),Nat.mul_zero]
    omega
  | succ l ih =>
    intro k h hk
    have t := ih (k+1) (by omega) (by omega)
    have r := Nat.mul_le_mul_right (mass n k) (ratio k hk)
    rw [Nat.mul_assoc,← massRatio,Nat.mul_add,Nat.add_mul ((a+1)*k),
      Nat.mul_assoc (a+1) k,Nat.mul_assoc a] at r
    have single : (a+1)*mass n (k+1) ≤ a*mass n k := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
      rw [Nat.mul_left_comm (k+1) a,Nat.mul_left_comm (k+1) (a+1)]
      omega
    calc
      _ = (a+1)*mass n (k+1)+(a+1)*upper n (k+1+1) := by
        rw [← Nat.mul_add,← upperSplit]
      _ ≤ _ := Nat.add_le_add single t
      _ = _ := by rw [← Nat.mul_add,← upperSplit]

theorem gentle {a n u : Nat}
    (ratio : ∀ i ≤ u, (a+1)*i+a*(i+1) ≤ (a+1)*n) (j : Nat) (hj : j ≤ u) :
    a * mass n j ≤ (a+1)*mass n (j+1) := by
  have r := Nat.mul_le_mul_right (mass n j) (ratio j hj)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc a,Nat.mul_assoc (a+1) n,
    ← massRatio,Nat.mul_add (a+1)] at r
  -- The factor j+1 cancels on both sides.
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
  rw [Nat.mul_left_comm (j+1) a,Nat.mul_left_comm (j+1) (a+1)]
  omega

theorem halfBlock {a b n : Nat} (ha : 0 < a)
    (dec : ∀ j ≥ b, (a+1)*upper n (j+1) ≤ a*upper n j) (k : Nat) (hk : b ≤ k) :
    2*upper n (k+a) ≤ upper n k := by
  have aux (l : Nat) : (a+l)*upper n (k+l) ≤ a*upper n k := by
    induction l with
    | zero => simp
    | succ l ih =>
      have t := dec (k+l) (by omega)
      have s := Nat.mul_le_mul_left l (upperMono n (by omega : k+l ≤ k+l+1))
      rw [Nat.add_mul,Nat.one_mul] at t
      rw [Nat.add_mul] at ih
      rw [← Nat.add_assoc,← Nat.add_assoc k,Nat.add_mul,Nat.add_mul,Nat.one_mul]
      omega
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [← Nat.mul_assoc,Nat.mul_two]
  exact aux a

theorem decayBlocks {a b n : Nat} (ha : 0 < a)
    (ratio : ∀ i ≥ b, (a+1)*n ≤ (a+1)*i+a*(i+1)) (m : Nat) :
    2^m * upper n (b+a*m) ≤ 2^n := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.one_mul]
    rw [← upperZero n]
    exact upperMono n (by omega)
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (halfBlock ha (decay ratio) _ (by omega))) ih

theorem massBlock {a n u : Nat} (soft : ∀ i ≤ u, a*mass n i ≤ (a+1)*mass n (i+1))
    (l j : Nat) (hl : l ≤ a) (hj : j+l ≤ u) : l * mass n j ≤ 2*upper n j := by
  induction l generalizing j with
  | zero => simp
  | succ l ih =>
    have w := ih (j+1) (by omega) (by omega)
    have step : l*mass n j ≤ l*mass n (j+1)+mass n j := by
      by_cases h : mass n j ≤ mass n (j+1)
      · exact Nat.le_trans (Nat.mul_le_mul_left _ h) (by omega)
      have m := Nat.mul_le_mul_left (a-l) (Nat.le_of_not_ge h)
      have t := soft j (by omega)
      rw [Nat.succ_mul] at t
      have p (x : Nat) : (a-l)*x+l*x=a*x := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
      have := p (mass n j)
      have := p (mass n (j+1))
      omega
    rw [Nat.succ_mul,upperSplit n j]
    omega

theorem compareTail {d n u : Nat} (hd : 0 < d)
    (soft : ∀ i ≤ u, (1000*d)*mass n i ≤ (1000*d+1)*mass n (i+1))
    (k l : Nat) (limit : k+l+400*d ≤ u) (ll : l ≤ 2*d) :
    99 * upper n k ≤ 100 * upper n (k+l) := by
  have aux (j : Nat) (hj : j ≤ l) :
      400*d*upper n k ≤ 400*d*upper n (k+j)+j*(2*upper n k) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := massBlock soft (400*d) (k+j) (by omega) (by omega)
      have b := upperMono n (by omega : k ≤ k+j)
      have c := congrArg (fun x => 400*d*x) (upperSplit n (k+j))
      rw [Nat.mul_add] at c
      specialize ih (by omega)
      rw [← Nat.add_assoc,Nat.succ_mul j]
      omega
  have h := aux l (Nat.le_refl _)
  have st := Nat.mul_le_mul_right (2*upper n k) ll
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [Nat.mul_left_comm d 99,Nat.mul_left_comm d 100]
  rw [Nat.mul_assoc 400,Nat.mul_assoc 400] at h
  rw [show 2*d*(2*upper n k) = 4*(d*upper n k) by rw [show 4=2*2 by decide];ac_rfl] at st
  omega
end Offset
