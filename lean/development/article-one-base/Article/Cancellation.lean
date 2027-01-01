import Article.Series
import Article.Descent

/-! The two parts of the cross difference in Section 7.3.
Fast coefficients live in R. Evaluated coefficients live in K. -/
namespace Article.Cancellation
open Lean.Grind Article.Descent Article.Series

variable {R K : Type} [CommRing R] [Field K]
abbrev Coeff (R : Type) := List Nat → R

def Supported (f : Coeff R) (top : List Nat) :=
  ∀ i, f i ≠ 0 → i = top ∨ Earlier i top

/-- g is the translated polynomial. Both leading factors are kept. -/
theorem leadingDrops {f g h : Coeff R} {a b : List Nat} (c : R)
    (sf : Supported f a) (sg : Supported g a)
    (cross : ∀ i, h i = c * (f a * g i - g a * f i)) (nz : h b ≠ 0) :
    Earlier b a := by
  rw [cross] at nz
  have ne : b ≠ a := by intro e; subst b; grind
  by_cases hf : f b = 0
  · have hg : g b ≠ 0 := by intro h; grind
    exact (sg b hg).resolve_left ne
  · exact (sf b hf).resolve_left ne

def rotated (factor f : Series K) : Series K := fun n => factor n * f n

theorem orderPreserved {f h : Series K} (A B factor : Series K)
    (eq : ∀ n, h n = prod A (rotated factor f) n - prod B f n)
    (w : Nat) (v : Before f w) : Before h w := by
  have rot : Before (rotated factor f) w := by
    intro n hn
    unfold rotated
    rw [v n hn]
    grind
  intro n hn
  rw [eq,productBefore rot A n hn,productBefore v B n hn]
  grind

/-- The state type encodes nonzero polynomials at a fixed slope.
The open input is construction of a nonzero cleared cross difference
with these coefficient identities and local degree bounds. -/
structure Model (P R K : Type) [CommRing R] [Field K] where
  lead : P → List Nat
  coeff : P → Coeff R
  eval : P → Series K
  degree : P → Nat
  height : P → Nat
  nonzero : ∀ p, coeff p (lead p) ≠ 0
  support : ∀ p, Supported (coeff p) (lead p)

variable {P : Type} (m : Model P R K)

def stage : Stage P :=
  ⟨m.lead, m.degree, m.height, fun p => Before (m.eval p)⟩

def LocalData (D C : Nat) :=
  ∀ p, m.degree p ≤ D → 0 < (m.lead p).sum →
    ∃ (q : P) (c : R) (g : Coeff R) (A B factor : Series K),
      (m.lead q).length = (m.lead p).length ∧
      Supported g (m.lead p) ∧
      (∀ i, m.coeff q i = c * (m.coeff p (m.lead p) * g i - g (m.lead p) * m.coeff p i)) ∧
      (∀ n, m.eval q n = prod A (rotated factor (m.eval p)) n - prod B (m.eval p) n) ∧
      m.degree q ≤ 2*m.degree p ∧ m.height q + 1 ≤ C * (m.height p + 1)

theorem localStep {D C : Nat} (h : LocalData m D C) : Step (stage m) D C := by
  intro p hp hx
  obtain ⟨q,c,g,A,B,factor,len,sg,cross,ev,dq,hq⟩ := h p hp hx
  exact ⟨q,len,leadingDrops c (m.support p) sg cross (m.nonzero q),dq,hq,
    orderPreserved A B factor ev⟩

theorem slopeBound
    (data : ∀ D, ∃ C, 0 < C ∧ LocalData m D C)
    (slow : ∀ D, ∃ A, ∀ q, m.degree q ≤ D → (m.lead q).sum = 0 →
      ∀ w, Before (m.eval q) w → w ≤ A * (m.height q + 1))
    (d r : Nat) :
    ∃ C, ∀ p, (m.lead p).length = r → (m.lead p).sum ≤ d → m.degree p ≤ d →
      ∀ H, m.height p ≤ H → ∀ w, Before (m.eval p) w → w ≤ C * (H + 1) := by
  apply oneSlope (stage m) _ slow d r
  intro D
  obtain ⟨C,hC,h⟩ := data D
  exact ⟨C,hC,localStep m h⟩
end Article.Cancellation
