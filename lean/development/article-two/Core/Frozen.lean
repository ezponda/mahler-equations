import Core.Transport
import Core.ProductFormula
import Core.Euler
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
noncomputable section
namespace II106
open Polynomial
variable {l q : ℕ} [Fact l.Prime] {K C : Type} [Field K] [CharZero K] [Field C] [CharP C l]
def good (l : ℕ) (p : Polynomial ℚ) := ∀ n, Nat.Coprime (p.coeff n).den l
structure Data (l q : ℕ) (I : Type) (G : I → Type) where
  A : I → Polynomial ℚ
  B : I → Polynomial ℚ
  D : I → Polynomial ℚ
  more : I → Finset ℕ
  P : I → ℕ → Polynomial ℚ
  p : ∀ i, G i → Polynomial ℚ
  a : ∀ i, G i → ℕ
  b : ∀ i, G i → ℕ
  ok : ∀ i, good l (A i) ∧ good l (B i) ∧ good l (D i) ∧
    (∀ d ∈ more i, 1 < d ∧ Nat.Coprime d (q*l) ∧ good l (P i d)) ∧
    (∀ g, good l (p i g) ∧ (p i g).eval 0 = 0 ∧ 0 < a i g ∧ 0 < b i g)
variable {I : Type} {G : I → Type} (t : Data l q I G)
def red (C : Type) [Field C] (p : Polynomial ℚ) : Polynomial C :=
  ∑ n ∈ p.support, monomial n ((p.coeff n).num / ((p.coeff n).den : C))
def rf (p : Polynomial C) : RatFunc C := algebraMap _ _ p
def sig (q : ℕ) (f : RatFunc C) :=
  rf (f.num.comp (X^q)) / rf (f.denom.comp (X^q))
def valid (l q m : ℕ) := 0 < m ∧ Nat.Coprime m (q*l)
def cob (q : ℕ) (d : Cˣ → ℚ) :=
  ∃ u : Cˣ →₀ ℚ, ∀ y, d y = u (y^q) - u y
def divA (i : I) (m : ℕ) (y : Cˣ) : ℚ :=
  rootMultiplicity ((y:C)^m) (red C (t.A i))
def tests (C : Type) [Field C] (t : Data l q I G) : Prop :=
  (∀ i, red C (t.A i) * red C (t.B i) * red C (t.D i) ≠ 0) ∧
  (∀ i m, valid l q m → ¬ cob q (divA t i m : Cˣ → ℚ)) ∧
  (∀ i m j n, valid l q m → valid l q n → (i,m) ≠ (j,n) →
    ∀ r : ℚ, 0 < r → ¬ cob q (fun y : Cˣ => divA t i m y - r * divA t j n y)) ∧
  ∀ i, let A := rf (red C (t.A i))
       let B := rf (red C (t.B i))
       let D := rf (red C (t.D i))
       (¬ ∃ u v : RatFunc C, sig q u - u = D/A ∧
         sig q v - A^(l-1)*v = B/A*(u-(sig q u)^l)) ∧
       (∀ n : Fin l, ¬ ∃ f : RatFunc C, (q : RatFunc C) * sig q f - f =
         rf (X * derivative (red C (t.A i))) / A + (n.val : RatFunc C)) ∧
       (∀ s : Finset (G i), ∀ r : G i → C, (∃ g ∈ s, r g ≠ 0) →
         ¬ ∃ f : RatFunc C, f.denom.eval 0 ≠ 0 ∧ f.num.eval 0 = 0 ∧
          f - A*sig q f - B*(sig q f)^l =
          ∑ g ∈ s, rf (Polynomial.C (r g) * red C (t.p i g)) /
            rf ((1-X^(t.a i g))^(t.b i g)))

abbrev Germ (K : Type) [Field K] := PowerSeries (PowerSeries (PowerSeries K))
def liftP (K : Type) [Field K] [CharZero K] (p : Polynomial ℚ) : Polynomial K :=
  p.map (algebraMap ℚ K)
def constP (K : Type) [Field K] [CharZero K] (p : Polynomial ℚ) : Germ K :=
  PowerSeries.C (PowerSeries.C (liftP K p).toPowerSeries)
def weight (i : I) (x : K × K) (d : ℕ) : Polynomial K :=
  if d = 1 then liftP K (t.A i) + Polynomial.C x.2 * liftP K (t.D i)
  else if d = l then Polynomial.C x.1 * liftP K (t.B i)
  else Polynomial.C (l:K) * liftP K (t.P i d)
def branch (i : I) (x : K × K) (d : ℕ) : Germ K :=
  PowerSeries.C (PowerSeries.C (weight t i x d).toPowerSeries) +
  (if d = 1 then PowerSeries.X * constP K (t.D i)
   else if d = l then PowerSeries.C PowerSeries.X * constP K (t.B i) else 0)
def alphabet (i : I) := insert 1 (insert l (t.more i))
def subst (n : ℕ) (f : Germ K) : Germ K :=
  if h : n ≠ 0 then II105.expandParameters n h f else 0
def solves (i : I) (x : K × K) (g : G i) (f : Germ K) :=
  (∀ r s, PowerSeries.coeff 0 (II105.hassePair r s f) = 0) ∧
  constP K ((1-X^(t.a i g))^(t.b i g)) *
    (f - ∑ d ∈ alphabet t i, branch t i x d * subst (q*d) f) = constP K (t.p i g)
def vertex (i : I) (x : K × K) (d : ℕ) :=
  d ∈ alphabet t i ∧ weight t i x d ≠ 0 ∧
  ∃ h : ℕ → ℝ, (∀ a b, 0 < a → 0 < b → h (a*b) = h a + h b) ∧ ∀ e ∈ alphabet t i, weight t i x e ≠ 0 → e ≠ d → h e < h d
variable (N : I → Set (K × K))
abbrev Block := Σ i, ↥(N i)
abbrev Coord (G : I → Type) (N : I → Set (K × K)) :=
  Σ b : Block N, G b.1 × ℕ × ℕ × ℕ × ℕ
def pivot (α : K) (H : ℕ) (b : Block N) :=
  ∀ i : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
    (weight t b.1 b.2.val d).eval (α^(q^(H+i)*n)) ≠ 0
abbrev Index (q : ℕ) (G : I → Type) (N : I → Set (K × K)) :=
  {z : Coord G N // 0 < z.2.2.1 ∧ Nat.Coprime z.2.2.1 q}
def diff (p : Polynomial K × Polynomial K) :=
  (X * (derivative p.1 * p.2 - p.1 * derivative p.2), p.2^2)
def shifted (b : Block N) (g : G b.1) (n i r s : ℕ) : II105.AffineRow K (Index q G N) :=
  if h : 0 < n ∧ Nat.Coprime n q then
    II105.coordinate ⟨⟨b,g,n,i,r,s⟩,h⟩ else 0
def row (α : K) (h : ℕ) (z : Index q G N) : II105.AffineRow K (Index q G N) :=
  let b := z.val.1
  let (g,n,j,r,s) := z.val.2
  let y := α^(q^h*n)
  let pair := diff^[j] (liftP K (t.p b.1 g), (1-X^(t.a b.1 g))^(t.b b.1 g))
  (if r = 0 ∧ s = 0 then pair.1.eval y / pair.2.eval y else 0, 0) +
  ∑ d ∈ alphabet t b.1, ∑ i ∈ Finset.range (j+1),
    let factor := (j.choose i : K) * ((q*d : ℕ) : K)^i
    let atY := fun p : Polynomial K => ((fun f : Polynomial K => X * derivative f)^[j-i] p).eval y
    let next := shifted (q := q) (G := G) N b g (n*d) i
    (factor * atY (weight t b.1 b.2.val d)) • next r s +
    (if d = l ∧ 0 < r then (factor * atY (liftP K (t.B b.1))) • next (r-1) s else 0) +
    (if d = 1 ∧ 0 < s then (factor * atY (liftP K (t.D b.1))) • next r (s-1) else 0)

variable [Algebra K ℂ]
def valAt (α : K) (F : ∀ b : Block N, G b.1 → Germ K) (H : ℕ) (z : Index q G N) : ℂ :=
  let (g,n,j,r,s) := z.val.2
  let f := II105.theta^[j] (II105.hassePair r s (F z.val.1 g))
  ∑' k : ℕ, algebraMap K ℂ (PowerSeries.coeff k f) * (algebraMap K ℂ α)^(q^H*n*k)

def Main (C L : Type) [Field C] [CharP C l] [IsAlgClosed C] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
    [NormedField L] [NormedAlgebra ℚ_[l] L] [IsAlgClosure ℚ_[l] L]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [∀ i, Nonempty (G i)] (j : K →+* L) (α : K) : Prop :=
  2 ≤ q → Nat.Coprime q l → tests C t →
  0 < ‖algebraMap K ℂ α‖ → ‖algebraMap K ℂ α‖ < 1 →
  (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
  ∀ F : ∀ b : Block N, G b.1 → Germ K,
  (∀ b g, solves t b.1 b.2.val g (F b g)) →
  let V := valAt (q := q) N α F
  ((∀ b, pivot t N α 0 b) → AlgebraicIndependent K (V 0)) ∧
  ∀ m : ℕ, ∀ z : Fin m → Index q G N, ∀ level : Fin m → ℕ,
    let ok := fun H => ∀ i, level i ≤ H ∧ pivot t N α H (z i).val.1
    let u := fun i => V (level i) (z i)
    (∃ H, ok H) ∧ ∀ H, ok H →
      ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
        (∀ a, ∃ i, (e a).val.1 = (z i).val.1) ∧
        (∀ i, let R := II105.advance (row t N α) (level i) (z i) (H-level i)
              b i = R.1 ∧ (∀ a, M i a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
        II105.AffineFormula M b u (V H ∘ e) ∧ II105.RankFormula M b u
end II106
