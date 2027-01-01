import Mixed.Definitions
namespace Mixed
open Lean.Grind
variable {R : Type} [CommRing R]

theorem rowAdd (c : Nat → Nat → R) (f g : Nat → R) (x : R) (i j : Nat) :
    fromRow c (fun k => f k + x * g k) i j =
    fromRow c f i j + x * fromRow (fun _ _ => 0) g i j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    simp only [fromRow, ih]
    grind

theorem observeAdd (w : List (R × Nat × Nat)) (c : Nat → Nat → R)
    (f g : Nat → R) (x : R) :
    observe w (fromRow c (fun k => f k + x * g k)) =
    observe w (fromRow c f) + x * observe w (fromRow (fun _ _ => 0) g) := by
  induction w with
  | nil => simp [observe]; grind
  | cons a w ih =>
    simp only [observe, List.map_cons, List.sum_cons, rowAdd] at ih ⊢
    grind

theorem rowLocal (c : Nat → Nat → R) (f g : Nat → R) (i j : Nat)
    (h : ∀ k ≤ i+j, f k = g k) : fromRow c f i j = fromRow c g i j := by
  induction j generalizing i with
  | zero => exact h i (by omega)
  | succ j ih =>
    simp only [fromRow]
    rw [ih i (by intros; apply h; omega),
      ih (i+1) (by intros; apply h; omega)]

theorem observeLocal (w : List (R × Nat × Nat)) (c : Nat → Nat → R)
    (f g : Nat → R) (L : Nat) (hw : ∀ t ∈ w, t.2.1 + t.2.2 < L)
    (h : ∀ k < L, f k = g k) : observe w (fromRow c f) = observe w (fromRow c g) := by
  unfold observe
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have ht' := hw t ht
  rw [rowLocal c f g t.2.1 t.2.2 (by intros; apply h; omega)]
end Mixed
