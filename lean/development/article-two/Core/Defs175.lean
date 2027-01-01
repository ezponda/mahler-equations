import Core.One174
noncomputable section
namespace II175
open II106 II174
variable {C I : Type} [Field C] {G : I → Type} {q l : ℕ}

def Period (q : ℕ) (x : Cˣ) (n : ℕ) := 0 < n ∧ x^(q^n) = x
def Periodic (q : ℕ) (x : Cˣ) := ∃ n, Period q x n
def Tower (q : ℕ) (x y : Cˣ) :=
  ¬ Periodic q y ∧ ∃ n : ℕ, y^(q^n) = x
def Free (q : ℕ) (A : Polynomial C) (x : Cˣ) :=
  Periodic q x ∧ A.eval (x:C) = 0 ∧ ∀ y, Tower q x y → A.eval (y:C) ≠ 0
def Level (q : ℕ) (j : ℕ) (y : Cˣ) :=
  y^(q^j) = 1 ∧ ∀ k : ℕ, k < j → y^(q^k) ≠ 1

def cyc (q : ℕ) (A : Polynomial C) (m : ℕ) (x : Cˣ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, (A.rootMultiplicity (((x^(q^j))^m : Cˣ) : C) : ℚ)
def Distinct (q : ℕ) (A B : Polynomial C) (m n : ℕ) :=
  ∀ r : ℚ, ∃ (x : Cˣ) (k : ℕ), Period q x k ∧ cyc q A m x k ≠ r * cyc q B n x k
def H1 (l q : ℕ) (A : I → Polynomial C) :=
  (∀ i m, valid l q m → ∃ (x : Cˣ) (k : ℕ), Period q x k ∧ cyc q (A i) m x k ≠ 0) ∧
  ∀ i m j n, valid l q m → valid l q n → (i,m) ≠ (j,n) → Distinct q (A i) (A j) m n

def H2 (l q : ℕ) (A D : Polynomial C) :=
  (∃ x, Free q A x ∧ Nat.Coprime (A.rootMultiplicity (x:C)) l) ∧
  (∃ x, Free q A x ∧ D.rootMultiplicity (x:C) < A.rootMultiplicity (x:C))

def Pole (f : RatFunc C) (y : Cˣ) := ord f y < 0
def Input (C : Type) [Field C] (t : Data l q I G) (i : I) (g : G i) :=
  rf (red C (t.p i g)) / rf ((1-Polynomial.X^(t.a i g))^(t.b i g))
def Combo (C : Type) [Field C] (t : Data l q I G) (i : I) (s : Finset (G i)) (r : G i → C) :=
  ∑ g ∈ s, rf (Polynomial.C (r g) * red C (t.p i g)) /
    rf ((1-Polynomial.X^(t.a i g))^(t.b i g))
def Pattern (l q : ℕ) (A B : Polynomial C) (j : ℕ) (f : RatFunc C) :=
  (∃ y : Cˣ, Level q j y ∧ Pole f y) ∧
  (∀ k, k ≠ j → ∀ y : Cˣ, Level q k y → ¬ Pole f y) ∧
  (j = 0 → ∃ y : Cˣ, Level q 1 y ∧ A.eval (y:C) ≠ 0 ∧
    (l:ℚ) * B.rootMultiplicity (y:C) ≠ ((l:ℚ)-1)*(-ord f 1))
def H3 (C : Type) [Field C] (t : Data l q I G) (i : I) :=
  let A := red C (t.A i)
  let B := red C (t.B i)
  B.eval 1 ≠ 0 ∧ ∃ j : ℕ, (∀ k, max 1 j < k → ∀ y : Cˣ, Level q k y → B.eval (y:C) ≠ 0) ∧
    ∀ (s : Finset (G i)) (r : G i → C), (∃ g ∈ s, r g ≠ 0) → Pattern l q A B j (Combo C t i s r)
end II175
