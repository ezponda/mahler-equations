import Mixed.Rectangle
namespace Mixed
variable {m n : Nat} {K : Type} (c : Data m n K)

def normal : Grid m n (Expr m n K) :=
  extend (pascal c) (edge Expr.var)

theorem reduceCell (i j : Nat) (hi : i ≤ m) (hj : j ≤ n) :
    Generated c (.var ⟨i, by omega⟩ ⟨j, by omega⟩)
      (fill (pascal c) (edge Expr.var) i j hi hj) := by
  match i, j with
  | 0, j =>
    rw [fill]
    simp [edge, hj]
    exact .refl _
  | i+1, 0 =>
    rw [fill]
    have e : edge (@Expr.var m n K) ⟨n+i+1, by omega⟩ =
        Expr.var ⟨i+1, by omega⟩ 0 := by
      simp [edge, Nat.not_le.mpr (show n < n+i+1 by omega)]
      congr 1
      omega
    rw [e]
    exact .refl _
  | i+1, j+1 =>
    rw [fill]
    exact .trans (.cell ⟨i,hi⟩ ⟨j,hj⟩) (.plus (.plus
      (reduceCell i (j+1) (by omega) hj)
      (reduceCell (i+1) j hi (by omega))) (.refl _))
termination_by i+j

theorem reduceExpr (x : Expr m n K) : Generated c x (x.sub (normal c)) := by
  induction x with
  | var i j => exact reduceCell c i j (by omega) (by omega)
  | lit => exact .refl _
  | plus _ _ hx hy => exact .plus hx hy
  | times _ _ hx hy => exact .times hx hy

theorem sound (t : Grid m n (Expr m n K)) (h : Local (pascal c) t)
    {x y} (e : Generated c x y) : x.sub t = y.sub t := by
  induction e with
  | cell i j => exact h i j
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | plus _ _ a b => simp only [Expr.sub, a, b]
  | times _ _ a b => simp only [Expr.sub, a, b]

end Mixed
