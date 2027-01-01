import Mixed.Definitions
namespace Targets
open Mixed

def Rectangle : Prop :=
  ∀ (m n : Nat) (A : Type) (r : Rule m n A) (b : Edge m n A),
    ∃ g : Grid m n A, Local r g ∧ edge g = b ∧
      ∀ f : Grid m n A, Local r f → edge f = b → f = g

def Carry : Prop :=
  ∀ (p N k : Nat) (l : List (Nat × Nat)), 2 ≤ p → l.length ≤ N →
    0 ∈ l.map Prod.fst →
    (∀ t ∈ l, ∃ d : Nat, t.2 = 1 + p^(N+1)*d) →
    p^k ∣ shifted p l → k*(p-1)+1 ≤ l.length

end Targets

open Mixed in
def Targets.Elimination : Prop :=
  ∀ (m n : Nat) (K : Type) (c : Data m n K) (x y : Expr m n K),
    Generated c x y ↔ ∀ t : Grid m n (Expr m n K), Local (pascal c) t → x.sub t = y.sub t

open Mixed Lean.Grind in
def Targets.Kernel : Prop :=
  ∀ (m n : Nat) (K R : Type) [CommRing R] (a : K → R) (v : Grid m n R)
    (c : Data m n K) (s : R → R), Substitution a v c s →
    ∀ x : Expr m n K, Span a v c (eval a v x) ↔ s (eval a v x) = 0

open Mixed Lean.Grind in
def Targets.Boundary : Prop :=
  ∀ (R : Type) [CommRing R] (n : Nat) (a b : List R),
    (∀ i, diffPow n (coeff a) i + shift a.length (reflectPoly b) i = 0) →
    (∀ x ∈ a, x = 0) ∧ (∀ x ∈ b, x = 0)

open Mixed in
def Targets.RemovePrime : Prop :=
  ∀ (I : Nat → Prop) (p n : Nat), PrimeFactor p → I p → n ≠ 0 →
    tau I n = tau (dropPrime I p) n + (if p ∣ n then tau I (n/p) else 0)

open Mixed in
def Targets.ScoreGap : Prop :=
  ∀ (rows : List SignRow) (centres shifts : Int → Prop)
    (d G : Nat) (cut : Int),
    (∀ x, centres x → cut + 2 * (d : Int) ≤ score rows x) →
    (∀ x, centres x → ∀ h : Int, h.natAbs ≤ G → h ≠ 0 →
      score rows (x+h) < cut - 2 * (d : Int)) →
    (∀ x, centres x → ∀ h : Int, h.natAbs ≤ G →
      ∀ a, shifts a → changes rows (x+h) (x+h+a) ≤ d) →
    ∀ x y a b, centres x → centres y → shifts a → shifts b →
      x+a ≠ y+b → G < (y+b-(x+a)).natAbs

open Mixed in
def Targets.CofactorDeficit : Prop :=
  ∀ t d u : Nat, u ≤ d →
    d * boxCount t d ≤ d * boxCount t (d-u) + t * u * boxCount t d

open Mixed Lean.Grind in
def Targets.RowTest : Prop :=
  ∀ (R : Type) [CommRing R] (L : Nat) (w : List (R × Nat × Nat))
    (c : Nat → Nat → R), (∀ t ∈ w, t.2.1 + t.2.2 < L) →
    ((∀ f : Nat → R, observe w (fromRow c f) = observe w (fromRow c (fun _ => 0))) ↔
     (∀ k < L, observe w (fromRow (fun _ _ => 0) (spike R k)) = 0))
