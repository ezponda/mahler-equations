import Mixed.Elimination
namespace Mixed
open Lean.Grind
variable {m n : Nat} {K R : Type} [CommRing R]
variable (a : K → R) (v : Grid m n R) (c : Data m n K)

theorem transport {x y : R} (h : Span a v c x) (e : x = y) : Span a v c y := e ▸ h

theorem difference {x y : Expr m n K} (h : Generated c x y) :
    Span a v c (eval a v x - eval a v y) := by
  induction h with
  | cell i j => exact .cell i j
  | refl x =>
    rw [show eval a v x - eval a v x = 0 by grind]
    exact .zero
  | symm h ih =>
    refine transport a v c (Span.scale (-1) ih) ?_
    grind
  | trans h g ih ig =>
    refine transport a v c (Span.add ih ig) ?_
    grind
  | plus h g ih ig =>
    simp only [eval]
    refine transport a v c (Span.add ih ig) ?_
    grind
  | @times x y u w h g ih ig =>
    simp only [eval]
    refine transport a v c (Span.add (.scale (eval a v y) ih) (.scale (eval a v u) ig)) ?_
    grind

variable {a v c} {s : R → R} (h : Substitution a v c s)
include h
theorem kills {x} (hx : Span a v c x) : s x = 0 := by
  induction hx with
  | zero => exact h.zero
  | cell i j =>
    have e := h.solves i j
    simp only [rule] at e ⊢
    rw [h.minus, h.plus, h.plus, h.const, e]
    grind
  | add hx hy ix iy => rw [h.plus, ix, iy]; grind
  | scale r hx ih => rw [h.times, ih]; grind

theorem onNormal (x : Expr m n K) :
    eval a v (x.sub (normal c)) = s (eval a v x) := by
  let t : Grid m n R := fun i j => eval a v (normal c i j)
  have ht : Local (rule a c) t := by
    intro i j
    unfold t normal
    rw [local_extend (pascal c) _ i j]
    rfl
  have he : edge t = edge v := by
    funext k
    have e := congrFun (edge_extend (pascal c) (edge Expr.var)) k
    unfold edge at e ⊢
    split at e <;> rename_i hh
    · simp only [dif_pos hh]
      exact congrArg (eval a v) e
    · simp only [dif_neg hh]
      exact congrArg (eval a v) e
  have eq : t = fun i j => s (v i j) := by
    calc
      t = extend (rule a c) (edge t) := (extend_edge _ t ht).symm
      _ = _ := by rw [he, ← h.fixed]; exact extend_edge _ _ h.solves
  induction x with
  | var i j => exact congrFun (congrFun eq i) j
  | lit k => exact (h.const k).symm
  | plus _ _ ix iy => simp only [Expr.sub, eval, ix, iy, h.plus]
  | times _ _ ix iy => simp only [Expr.sub, eval, ix, iy, h.times]

end Mixed
