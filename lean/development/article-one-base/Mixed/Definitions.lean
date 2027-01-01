import Std
namespace Mixed

/- Indices increase inward from the far corner. The two axes form the boundary. -/
abbrev Grid (m n : Nat) (A : Type) := Fin (m+1) → Fin (n+1) → A
abbrev Edge (m n : Nat) (A : Type) := Fin (n+m+1) → A
abbrev Rule (m n : Nat) (A : Type) := Fin m → Fin n → A → A → A

def Local {m n : Nat} {A : Type} (r : Rule m n A) (g : Grid m n A) : Prop :=
  ∀ i j, g i.succ j.succ = r i j (g i.castSucc j.succ) (g i.succ j.castSucc)

def edge {m n : Nat} {A : Type} (g : Grid m n A) : Edge m n A :=
  fun k => if h : k.val ≤ n then g 0 ⟨k.val, by omega⟩
           else g ⟨k.val-n, by omega⟩ 0

def mass (p : Nat) (l : List Nat) := (l.map (fun a => p^a)).sum

/-- Each pair records the excess valuation over the minimum and the
normalized digit after dividing the shift by its full prime power. -/
def shifted (p : Nat) (l : List (Nat × Nat)) :=
  (l.map (fun t => p^t.1 * t.2)).sum

end Mixed

namespace Mixed
inductive Expr (m n : Nat) (K : Type) where
  | var : Fin (m+1) → Fin (n+1) → Expr m n K
  | lit : K → Expr m n K
  | plus : Expr m n K → Expr m n K → Expr m n K
  | times : Expr m n K → Expr m n K → Expr m n K

variable {m n : Nat} {K : Type}
abbrev Data (m n : Nat) (K : Type) := Fin m → Fin n → K

def Expr.sub (t : Grid m n (Expr m n K)) : Expr m n K → Expr m n K
  | .var i j => t i j
  | .lit a => .lit a
  | .plus x y => .plus (x.sub t) (y.sub t)
  | .times x y => .times (x.sub t) (y.sub t)

def pascal (c : Data m n K) : Rule m n (Expr m n K) :=
  fun i j x y => .plus (.plus x y) (.lit (c i j))

inductive Generated (c : Data m n K) : Expr m n K → Expr m n K → Prop where
  | cell (i : Fin m) (j : Fin n) : Generated c (.var i.succ j.succ)
      (pascal c i j (.var i.castSucc j.succ) (.var i.succ j.castSucc))
  | refl (x) : Generated c x x
  | symm {x y} : Generated c x y → Generated c y x
  | trans {x y z} : Generated c x y → Generated c y z → Generated c x z
  | plus {x y u v} : Generated c x u → Generated c y v → Generated c (.plus x y) (.plus u v)
  | times {x y u v} : Generated c x u → Generated c y v → Generated c (.times x y) (.times u v)

end Mixed

namespace Mixed
open Lean.Grind
variable {m n : Nat} {K R : Type} [CommRing R]

def eval (a : K → R) (v : Grid m n R) : Expr m n K → R
  | .var i j => v i j
  | .lit k => a k
  | .plus x y => eval a v x + eval a v y
  | .times x y => eval a v x * eval a v y

def rule (a : K → R) (c : Data m n K) : Rule m n R :=
  fun i j x y => x + y + a (c i j)

/-- Closure under finite sums and ring multiples of local differences. -/
inductive Span (a : K → R) (v : Grid m n R) (c : Data m n K) : R → Prop where
  | zero : Span a v c 0
  | cell (i : Fin m) (j : Fin n) : Span a v c
    (v i.succ j.succ - rule a c i j (v i.castSucc j.succ) (v i.succ j.castSucc))
  | add {x y} : Span a v c x → Span a v c y → Span a v c (x+y)
  | scale (r : R) {x} : Span a v c x → Span a v c (r*x)

structure Substitution (a : K → R) (v : Grid m n R) (c : Data m n K) (s : R → R) : Prop where
  zero : s 0 = 0
  plus : ∀ x y, s (x+y) = s x + s y
  minus : ∀ x y, s (x-y) = s x - s y
  times : ∀ x y, s (x*y) = s x * s y
  const : ∀ k, s (a k) = a k
  fixed : edge (fun i j => s (v i j)) = edge v
  solves : Local (rule a c) (fun i j => s (v i j))
end Mixed

namespace Mixed
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Coefficients in ascending powers of X, with zero padding. -/
def coeff (a : List R) (i : Nat) : R := a[i]?.getD 0

def diff (f : Nat → R) : Nat → R
  | 0 => f 0
  | i+1 => f (i+1) - f i

def diffPow : Nat → (Nat → R) → Nat → R
  | 0, f => f
  | n+1, f => diff (diffPow n f)

def shift (m : Nat) (f : Nat → R) (i : Nat) : R :=
  if i < m then 0 else f (i-m)

/-- Horner evaluation in 1-X on coefficient streams. -/
def reflectPoly : List R → Nat → R
  | [] => fun _ => 0
  | a::t => fun i => coeff [a] i + diff (reflectPoly t) i
end Mixed

namespace Mixed

/-- Primality in the prime-divides-a-product formulation. -/
def PrimeFactor (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Membership of the prime set is an arbitrary predicate. -/
def Smooth (I : Nat → Prop) (d : Nat) : Prop :=
  ∀ r, PrimeFactor r → r ∣ d → I r

def dropPrime (I : Nat → Prop) (p : Nat) : Nat → Prop := fun r => I r ∧ r ≠ p

open Classical in
noncomputable def hit (I : Nat → Prop) (n d : Nat) : Nat :=
  if d ∣ n ∧ Smooth I d then 1 else 0

/-- The count of smooth divisors of n in the interval [1,k]. -/
noncomputable def tally (I : Nat → Prop) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => tally I n k + hit I n (k+1)

noncomputable def tau (I : Nat → Prop) (n : Nat) : Nat := tally I n n

end Mixed

namespace Mixed

/-- Each coordinate of a score takes one of the values -1, 1. -/
abbrev SignRow := Int → Bool

def score (l : List SignRow) (x : Int) : Int :=
  match l with
  | [] => 0
  | f :: r => (if f x then 1 else -1) + score r x

def changes (l : List SignRow) (x y : Int) : Nat :=
  match l with
  | [] => 0
  | f :: r => (if f x = f y then 0 else 1) + changes r x y

/-- The monomial count with its common factorial retained:
    boxCount t n = (n+1)...(n+t) = t! * binomial(n+t,t). -/
def boxCount : Nat → Nat → Nat
  | 0, _ => 1
  | t+1, n => (n+t+1) * boxCount t n

end Mixed

namespace Mixed
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Row j=0 is free. The local rule is g(i,j)-g(i+1,j)-g(i,j+1)=c(i,j). -/
def fromRow (c : Nat → Nat → R) (f : Nat → R) : Nat → Nat → R
  | i, 0 => f i
  | i, j+1 => fromRow c f i j - fromRow c f (i+1) j - c i j

/-- Finite linear observation, allowing repetitions and missing cells. -/
def observe (w : List (R × Nat × Nat)) (g : Nat → Nat → R) : R :=
  (w.map fun t => t.1 * g t.2.1 t.2.2).sum

def spike (R : Type) [CommRing R] (k i : Nat) : R := if i = k then 1 else 0
end Mixed
