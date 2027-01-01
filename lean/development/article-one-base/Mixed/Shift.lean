import Mixed.Definitions

namespace Mixed

theorem score_bound (l : List SignRow) (x y : Int) :
    score l x ≤ score l y + 2 * (changes l x y : Int) := by
  induction l with
  | nil => simp [score, changes]
  | cons f r ih =>
    cases hx : f x <;> cases hy : f y <;>
      simp [score, changes, hx, hy] <;> omega

theorem changes_swap (l : List SignRow) (x y : Int) :
    changes l x y = changes l y x := by
  induction l with
  | nil => rfl
  | cons f r ih =>
    cases hx : f x <;> cases hy : f y <;> simp [changes, hx, hy, ih]

theorem deficit (t d u : Nat) (hu : u ≤ d) :
    d * boxCount t d ≤ d * boxCount t (d-u) + t * u * boxCount t d := by
  induction t with
  | zero => simp [boxCount]
  | succ t ih =>
    let a := d-u+t+1
    have h : d+t+1 = a+u := by unfold a; omega
    have h' : d ≤ a+u := by omega
    have h1 := Nat.mul_le_mul_right a ih
    have h2 := Nat.mul_le_mul_right (u * boxCount t d) h'
    have h3 := Nat.le_add_right (a * (t * u * boxCount t d))
      (u * (t * u * boxCount t d))
    simp only [boxCount, h]
    change d * ((a+u) * boxCount t d) ≤
      d * (a * boxCount t (d-u)) + (t+1) * u * ((a+u) * boxCount t d)
    calc
      _ = (d * boxCount t d) * a + d * (u * boxCount t d) := by
        simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
      _ ≤ (d * boxCount t (d-u) + t * u * boxCount t d) * a +
          (a+u) * (u * boxCount t d) := Nat.add_le_add h1 h2
      _ = d * (a * boxCount t (d-u)) + (a * (t * u * boxCount t d) +
          (a+u) * (u * boxCount t d)) := by
        simp only [Nat.add_mul]; ac_rfl
      _ ≤ d * (a * boxCount t (d-u)) +
          ((a * (t * u * boxCount t d) + u * (t * u * boxCount t d)) +
          (a+u) * (u * boxCount t d)) :=
            Nat.add_le_add_left (Nat.add_le_add_right h3 _) _
      _ = _ := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; ac_rfl

end Mixed
