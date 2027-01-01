import Mathlib
import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Hilbert

/-!
# Run 152 · Appendix A of Article II (II-R10-rc2, `papers/II/paper/mult.tex`): locked statements

Nothing is proved here. Every printed statement of the appendix is a `Prop`, with the
printed locator. Later rounds prove these propositions and may not change them;
`BLUEPRINT.md` lists the one deliberate strengthening (the ambient clause of the cut lemma).

Translation used throughout (over an algebraically closed field, by the Nullstellensatz):
an irreducible closed subset `V ⊆ 𝔸ⁿ` is its prime ideal `I(V)`; the components of
`V ∩ {Q = 0}` are the minimal primes of `I(V) + (Q)`; `E ⊇ V` is `I(E) ≤ I(V)`;
a reduced union of components is the intersection of their ideals.

Hilbert functions and Hilbert polynomials come from openai/math (revision 0364b3e, Apache 2.0);
here only the general definitions are restated, through the printed text.
-/

noncomputable section

namespace A152

open MvPolynomial Filter

universe u v

/-! ## The appendix's notation (mult.tex 70–84) -/

section Notation

variable {C : Type u} [Field C] {σ : Type v}

/-- mult.tex 80–82: `h_X(m)`, the dimension over `C` of the restrictions to `X` of the
polynomials of total degree at most `m`; `X` is given by its ideal. -/
def hilb (I : Ideal (MvPolynomial σ C)) (m : ℕ) : ℕ :=
  Module.finrank C ((restrictTotalDegree σ C m).map (Ideal.Quotient.mkₐ C I).toLinearMap)

/-- A polynomial agreeing with `h_X(m)` for all large `m`. -/
def IsHilbPoly (I : Ideal (MvPolynomial σ C)) (p : Polynomial ℚ) : Prop :=
  ∀ᶠ m : ℕ in atTop, p.eval (m : ℚ) = (hilb I m : ℚ)

/-- mult.tex 80–84: "Degrees are those of projective closures … For `d = dim X` its leading
term is `(deg X) m^d / d!`." The degree is read off from that leading term. -/
def deg (I : Ideal (MvPolynomial σ C)) : ℚ :=
  open Classical in
  if h : ∃ p, IsHilbPoly I p then
    (Classical.choose h).natDegree.factorial * (Classical.choose h).leadingCoeff
  else 0

/-- Dimension of `X`, the Krull dimension of its coordinate ring. -/
def dim (I : Ideal (MvPolynomial σ C)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial σ C ⧸ I)

/-- mult.tex 70: `ν(Q) = ord_x Q(x, y(x))`, `ν(0) = +∞`, along an arc `σ → C[[x]]`. -/
def nu (arc : σ → PowerSeries C) (Q : MvPolynomial σ C) : ℕ∞ :=
  (aeval arc Q).order

/-- mult.tex 71–73: `μ(V) = min_{Q ∈ I(V)} ν(Q)`; `μ(𝔸ⁿ) = ν(0) = +∞`. -/
def mu (arc : σ → PowerSeries C) (I : Ideal (MvPolynomial σ C)) : ℕ∞ :=
  ⨅ Q ∈ I, nu arc Q

end Notation

/-! ## Constants of Theorem A.1 (mult.tex 39–46) -/

def cst (n : ℕ) : ℕ := 8 * n ^ 2
def Lc (n q Δ : ℕ) : ℕ := q * Δ ^ n
def Kst (n : ℕ) : ℕ := 2 * n.factorial * cst n ^ (n * (n + 1))
def C0c (n q Δ D : ℕ) : ℕ := D * Lc n q Δ ^ 2 * Kst n ^ 2
def Bc (n q Δ D r : ℕ) : ℕ := C0c n q Δ D ^ (r ^ 2)

/-! ## Interface of Theorem A.1: verbatim copy of `II105.germ`, `II105.rationalize`,
`II108.finiteEndomorphism`, `II108.FiniteSystem`, `II108.MultiplicityEstimate`
(runs 105 and 108, Codex). `INTERFACE.md` compares them with mult.tex 27–60. -/

def germ {E I : Type*} [Field E] (Z : I → PowerSeries E) (Q : MvPolynomial (Option I) E) :
    PowerSeries E :=
  aeval (fun i => i.elim PowerSeries.X Z) Q

def rationalize {E : Type*} [Field E] {I : Type*} :
    MvPolynomial (Option I) E →ₐ[E] MvPolynomial I (RatFunc E) :=
  aeval (fun i => i.elim (C RatFunc.X) X)

def finiteEndomorphism {R : Type*} [CommRing R] (f : R →+* R) : Prop := f.Finite

def FiniteSystem {E : Type*} [Field E] (q t Δ : ℕ)
    (y : Fin t → PowerSeries E) (d : Polynomial E)
    (num : Fin t → MvPolynomial (Option (Fin t)) E) : Prop :=
  ∃ hq : q ≠ 0,
    d.coeff 0 ≠ 0 ∧ d.natDegree ≤ Δ ∧ (Polynomial.X * d).natDegree ≤ Δ ∧
    (∀ i, (num i).totalDegree ≤ Δ ∧
      (algebraMap (Polynomial E) (PowerSeries E) d) * y i =
      germ (fun j => PowerSeries.expand q hq (y j)) (num i)) ∧
    finiteEndomorphism (aeval (R := RatFunc E) (fun i =>
      C ((algebraMap (Polynomial E) (RatFunc E) d)⁻¹) * rationalize (num i))).toRingHom

/-- mult.tex 27–51, explicit bound `mult:explicit`. -/
def MultiplicityEstimate {E : Type*} [Field E] [IsAlgClosed E] : Prop :=
  ∀ (q t D Δ : ℕ) (y : Fin t → PowerSeries E) (d : Polynomial E)
    (num : Fin t → MvPolynomial (Option (Fin t)) E),
    2 ≤ q → (q:E) ≠ 0 → 0 < t → 2 ≤ D → 2 ≤ Δ →
    (∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → germ y P ≠ 0) →
    FiniteSystem q t Δ y d num →
    let n := t+1
    let c := 8*n^2
    let L := q*Δ^n
    let Kstar := 2*n.factorial*c^(n*(n+1))
    let C₀ := D*L^2*Kstar^2
    let Bn := C₀^(n^2)
    ∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → P.totalDegree ≤ D →
      ∃ w ≤ D*(n*Bn)^(2*n^2), PowerSeries.coeff w (germ y P) ≠ 0

/-- mult.tex 53–58: the logarithmic bound, uniform in the dimension, with one absolute
constant for all fields, all data and all test polynomials (not part of `II108`). -/
def MultiplicityEstimateLog : Prop :=
  ∃ K₀ : ℝ, ∀ (E : Type u) [Field E] [IsAlgClosed E] (q t D Δ : ℕ)
    (y : Fin t → PowerSeries E) (d : Polynomial E)
    (num : Fin t → MvPolynomial (Option (Fin t)) E),
    2 ≤ q → (q:E) ≠ 0 → 0 < t → 2 ≤ D → 2 ≤ Δ →
    (∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → germ y P ≠ 0) →
    FiniteSystem q t Δ y d num →
    ∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → P.totalDegree ≤ D →
      Real.log (2 + ((germ y P).order.toNat : ℝ)) ≤
        K₀ * ((t + 1 : ℕ) : ℝ) ^ 4 * (Real.log D + Real.log q + ((t + 1 : ℕ) : ℝ) * Real.log Δ +
          ((t + 1 : ℕ) : ℝ) ^ 2 * Real.log (2 * ((t + 1 : ℕ) : ℝ)))

/-- The arc `x ↦ (x, y(x))` in the coordinates `Option (Fin t)` (`none` is `x`). -/
def arcOf {E : Type*} [Field E] {t : ℕ} (y : Fin t → PowerSeries E) :
    Option (Fin t) → PowerSeries E :=
  fun i => i.elim PowerSeries.X y

/-! ## Printed lemmas -/

section Lemmas

variable (C : Type u) [Field C] (σ : Type v) [Fintype σ]

/-- mult.tex 84–95, elementary Bézout: for irreducible `X` of dimension `d`, a nonempty proper
cut by a hypersurface of degree `e` has pure dimension `d - 1`, and the sum of the degrees of
its components is at most `e · deg X`. Locked over any field (the printed proof is
field-independent; the Hilbert-function lemma needs it over `C(u)`). -/
def BezoutStatement : Prop :=
  ∀ (X : Ideal (MvPolynomial σ C)) (Q : MvPolynomial σ C) (e d : ℕ),
    X.IsPrime → dim X = d → Q ∉ X → Q.totalDegree ≤ e → X ⊔ Ideal.span {Q} ≠ ⊤ →
    (∀ X' ∈ (X ⊔ Ideal.span {Q}).minimalPrimes, dim X' + 1 = d) ∧
    ∀ S : Finset (Ideal (MvPolynomial σ C)),
      (↑S : Set (Ideal (MvPolynomial σ C))) ⊆ (X ⊔ Ideal.span {Q}).minimalPrimes →
      ∑ X' ∈ S, deg X' ≤ e * deg X

/-- mult.tex 173–181, Lemma A.3 (Kollár): the only allowed premise, as a named hypothesis.
Source: J. Kollár, *Effective Nullstellensatz for arbitrary ideals*, JEMS 1 (1999) 313–337,
Definitions 2.9, 2.11 and Theorem 6.1 (pp. 321–322, 331–332). -/
def KollarStatement : Prop :=
  ∀ (X : Ideal (MvPolynomial σ C)) (Q : MvPolynomial σ C) (H T : ℕ),
    X.IsPrime → X ≠ ⊥ → deg X = H → Q.totalDegree ≤ T → Q ∉ X →
    ∃ (k : ℕ) (P : Fin k → Ideal (MvPolynomial σ C)) (a : Fin k → ℕ),
      (∀ j, (P j).IsPrime ∧ X ⊔ Ideal.span {Q} ≤ P j ∧ 0 < a j) ∧
      (∏ j, P j ^ a j) ≤ X ⊔ Ideal.span {Q} ∧
      ∑ j, a j ≤ Fintype.card σ * H * T

/-- mult.tex 195–206, Lemma A.4 (cut), for an arbitrary arc. The printed `w` is a positive
real; integer `w` is equivalent because `μ` and `ν` take values in `ℕ ∪ {∞}` (use `⌈w⌉`).
The last clause is the ambient case proved at mult.tex 209–211 and used at mult.tex 409–411. -/
def CutStatement [IsAlgClosed C] : Prop :=
  ∀ (arc : σ → PowerSeries C) (X : Ideal (MvPolynomial σ C)) (Q : MvPolynomial σ C)
    (H T w : ℕ),
    X.IsPrime → deg X = H → Q ∉ X → Q.totalDegree ≤ T → 0 < w →
    (w : ℕ∞) ≤ mu arc X → (w : ℕ∞) ≤ nu arc Q →
    ∃ X' ∈ (X ⊔ Ideal.span {Q}).minimalPrimes,
      dim X' + 1 = dim X ∧ deg X' ≤ H * T ∧
      (w : ℕ∞) ≤ ((Fintype.card σ * H * T : ℕ) : ℕ∞) * mu arc X' ∧
      (X = ⊥ → (w : ℕ∞) ≤ (T : ℕ∞) * mu arc X')

/-- mult.tex 229–233, Lemma A.5, upper bound (Chardin). -/
def HilbertUpperStatement [IsAlgClosed C] : Prop :=
  ∀ (X : Ideal (MvPolynomial σ C)) (d : ℕ), X.IsPrime → dim X = d →
    ∀ m : ℕ, (hilb X m : ℚ) ≤ deg X * ((m + d).choose d)

/-- mult.tex 234–240, Lemma A.5, lower bound. `S` is a set of distinct `d`-dimensional
components of the zero set of `F`; other components may have any dimension. -/
def HilbertLowerStatement [IsAlgClosed C] : Prop :=
  ∀ (F : Finset (MvPolynomial σ C)) (b d : ℕ) (S : Finset (Ideal (MvPolynomial σ C))),
    1 ≤ b → (∀ f ∈ F, f.totalDegree ≤ b) →
    (↑S : Set (Ideal (MvPolynomial σ C))) ⊆
      (Ideal.span (F : Set (MvPolynomial σ C))).minimalPrimes →
    (∀ p ∈ S, dim p = d) →
    ∀ m : ℕ, Fintype.card σ * b ≤ m →
      deg (S.inf id) * ((m - Fintype.card σ * b + d).choose d) ≤ (hilb (S.inf id) m : ℚ)

/-- mult.tex 358–367, Lemma A.6 (separation). -/
def SeparationStatement [IsAlgClosed C] : Prop :=
  ∀ (V W : Ideal (MvPolynomial σ C)) (r T : ℕ),
    V.IsPrime → W.IsPrime → V ≠ W → r ≤ Fintype.card σ →
    dim V = ((Fintype.card σ - r : ℕ) : WithBot ℕ∞) →
    dim W = ((Fintype.card σ - r : ℕ) : WithBot ℕ∞) →
    0 < T → cst (Fintype.card σ) ^ (Fintype.card σ + 1) ∣ T →
    (∃ G : MvPolynomial σ C, G.totalDegree ≤ T ∧ ((G ∈ V ∧ G ∉ W) ∨ (G ∈ W ∧ G ∉ V))) ∨
    (∃ (E : Ideal (MvPolynomial σ C)) (s : ℕ), E.IsPrime ∧ (E ≤ V ∨ E ≤ W) ∧ s < r ∧
      dim E = ((Fintype.card σ - s : ℕ) : WithBot ℕ∞) ∧
      deg E * (T : ℚ) ^ (r - s) ≤ Kst (Fintype.card σ) * deg V)

end Lemmas

/-- mult.tex 99–104, Lemma A.2 (comparison under the power map), in the setting of
Theorem A.1. `V` is a proper irreducible closed subset (`μ` is defined only for those). -/
def CompareStatement (E : Type u) [Field E] [IsAlgClosed E] : Prop :=
  ∀ (q t Δ : ℕ) (y : Fin t → PowerSeries E) (d : Polynomial E)
    (num : Fin t → MvPolynomial (Option (Fin t)) E),
    2 ≤ q → (q:E) ≠ 0 → 0 < t → 2 ≤ Δ →
    (∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → germ y P ≠ 0) →
    FiniteSystem q t Δ y d num →
    ∀ V : Ideal (MvPolynomial (Option (Fin t)) E), V.IsPrime → V ≠ ⊥ → 1 < mu (arcOf y) V →
      ∃ W : Ideal (MvPolynomial (Option (Fin t)) E), W.IsPrime ∧ W ≠ V ∧
        dim W = dim V ∧ deg W ≤ (Lc (t + 1) q Δ : ℚ) * deg V ∧
        mu (arcOf y) V ≤ mu (arcOf y) W

/-! ## Formal infrastructure (not printed; stated here so that its use is visible) -/

section Infrastructure

variable (C : Type u) [Field C] (σ : Type v) [Fintype σ]

/-- Degrees of irreducible varieties are positive integers (used in the descent: the ratio
`H / B_r` is at least `1 / B_n`). -/
def DegreeNatStatement : Prop :=
  ∀ X : Ideal (MvPolynomial σ C), X.IsPrime → ∃ k : ℕ, 1 ≤ k ∧ deg X = k

/-- Additivity of the degree on a reduced union of distinct components of one dimension
(mult.tex 91–95, "the degree counts the components with their generic lengths"). -/
def DegreeAddStatement : Prop :=
  ∀ (S : Finset (Ideal (MvPolynomial σ C))) (d : ℕ),
    (∀ p ∈ S, p.IsPrime ∧ dim p = d) → deg (S.inf id) = ∑ p ∈ S, deg p

end Infrastructure

end A152
