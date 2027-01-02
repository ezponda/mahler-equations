/-
Copyright: formalization of Paper II R6 (A. Ezpondaburu), "Algebraic Independence and Rank in
Mixed-Base Mahler Equations".

`MahlerII/Assumptions.lean` — the ONLY file containing assumptions.

Every external input (published results Mathlib lacks) and every in-paper lemma that is not
(yet) formalized is recorded here as a hypothesis `structure` (never as a global `axiom`).
A theorem elsewhere that takes one of these structures as an argument is "proved modulo" it.
Each entry carries the citation and the manuscript locator (file and lines in `02-Source/paper`).
-/
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Operations

namespace MahlerII.Assumptions

/-! ## Appendix A: the descent interface (Theorem A.1, `mult:estimate`)

The proof of Theorem A.1 (mult.tex 495–542) only uses, about the irreducible varieties it
meets, their codimension `r`, degree `H`, contact `μ`, and three lemmas:

* Lemma A.2 `mult:compare` (mult.tex 129–208): for `μ(V) > 1` a second variety `W ≠ V` of the
  same dimension, `deg W ≤ L deg V`, `μ(W) ≥ μ(V)`;
* Lemma A.5 `mult:separation` (mult.tex 446–491) with `T = C₀^{2r}`: either a separator of
  degree `≤ T`, or an enlargement `E` of codimension `s < r` with `deg E ≤ K* deg V T^{-(r-s)}`;
* Lemma A.3 `mult:cut` (mult.tex 246–288): cutting by the separator (degree `≤ T`) the variety
  (of degree `≤ L deg V`) on which it does not vanish gives codimension `r+1`,
  degree `≤ L deg V T` and contact `≥ μ(V)/(n L deg V T)`.

`DescentData` packages exactly these conclusions, combined as they are used at mult.tex 505–528,
together with the ambient start (mult.tex 496–498) and dominance (mult.tex 104–107, 404).
The varieties are abstract: `Var` is any type. Contact is natural-valued (finite by algebraic
independence, mult.tex 104). Codimension `0` (the ambient space) is NOT excluded for the
enlargement `E`; the descent itself rules it out, exactly as the paper does (mult.tex 528–528).
-/

/-- Hypothesis structure: conclusions of Lemmas A.2, A.3, A.5 (and the ambient case of A.3)
for one fixed test polynomial `P` with `ν(P) = nuP`, in the form used by the descent.
Constants: `n = t+1`, `L = qΔⁿ`, `Kstar = K*`, `C0 = C₀`, `D` the degree bound (mult.tex 63–67). -/
structure DescentData (n D L Kstar C0 : ℕ) where
  /-- irreducible closed subsets of `𝔸ⁿ_C` met by the descent -/
  Var : Type
  codim : Var → ℕ
  deg : Var → ℕ
  /-- `μ(V) = min_{Q ∈ I(V)} ord_x Q(x, y(x))` (mult.tex 98–102) -/
  mu : Var → ℕ
  /-- `ν(P) = ord_x P(x, y(x))` for the fixed nonzero test polynomial `P` of degree `≤ D` -/
  nuP : ℕ
  deg_pos : ∀ V, 1 ≤ deg V
  codim_le : ∀ V, codim V ≤ n
  /-- ambient case of Lemma A.3 (mult.tex 260–271, 496–498): a hypersurface of degree `≤ D`
  and contact `≥ ν(P)/D` -/
  start : 0 < nuP → ∃ V, codim V = 1 ∧ deg V ≤ D ∧ nuP ≤ D * mu V
  /-- dominance over the parameter (mult.tex 104–107, 505): `μ(V) > 1` forces `codim V < n` -/
  codim_lt : ∀ V, 1 < mu V → codim V < n
  /-- one step of the descent (Lemmas A.2, A.5, A.3; mult.tex 505–528), `T_r = C0^(2r)` -/
  step : ∀ V, 1 < mu V →
    (∃ V', codim V' = codim V + 1 ∧ deg V' ≤ L * deg V * C0 ^ (2 * codim V) ∧
        mu V ≤ n * (L * deg V * C0 ^ (2 * codim V)) * mu V') ∨
    (∃ E, codim E < codim V ∧
        deg E * C0 ^ (2 * codim V * (codim V - codim E)) ≤ Kstar * deg V ∧ mu V ≤ mu E)

/-! ## Kollár's algebraic Bézout theorem (used in Lemma A.3)

J. Kollár, *Effective Nullstellensatz for arbitrary ideals*, J. Eur. Math. Soc. 1 (1999)
313–337, Theorem 6.1 (arXiv math/9805091 numbering; the manuscript cites Definitions 2.9,
2.11 and Theorem 6.1, pp. 321–322, 331–332). Over ANY field `K`, for ideals
`I₁,…,I_m ⊂ K[x₁..x_n]` there are primes `P_j ⊇ I₁+…+I_m` and `a_j ∈ ℕ` with
`∏ P_j^{a_j} ⊆ I₁+…+I_m` and `Σ a_j ≤ n · ∏ arith-deg I_i`.
Manuscript locator: mult.tex 276–278 (proof of `mult:cut`).

Mathlib has no arithmetic degree, so the degree function is a parameter `adeg`; the
assumption records Kollár's conclusion for the pair `I(X)`, `(Q)` with
`arith-deg I(X) = deg X = adeg X` and `arith-deg (Q) = deg Q ≤ T` (mult.tex 276–278). -/

/-- Hypothesis structure: Kollár's Theorem 6.1 for `J = X + (Q)`, `X` prime, with the bound
`Σ a_j ≤ n · adeg X · T` whenever `Q` has total degree `≤ T`. -/
structure KollarBezout (C : Type*) [Field C] (n : ℕ)
    (adeg : Ideal (MvPolynomial (Fin n) C) → ℕ) : Prop where
  bezout : ∀ (X : Ideal (MvPolynomial (Fin n) C)) (Q : MvPolynomial (Fin n) C) (T : ℕ),
    X.IsPrime → Q ∉ X → Q.totalDegree ≤ T →
    ∃ (k : ℕ) (P : Fin k → Ideal (MvPolynomial (Fin n) C)) (a : Fin k → ℕ),
      (∀ j, (P j).IsPrime ∧ X ⊔ Ideal.span {Q} ≤ P j) ∧
      (∏ j, P j ^ a j) ≤ X ⊔ Ideal.span {Q} ∧
      ∑ j, a j ≤ n * adeg X * T

/-! ## Hilbert-function bounds (Lemma A.4 `mult:hilbert`, used by Lemma A.5)

Upper bound: M. Chardin, Bull. Soc. Math. France 117 (1989) 305–318.
Lower bound: M. Chardin and P. Philippon, J. Algebraic Geom. 8 (1999) 471–481, Corollary 3,
and the authors' erratum. Manuscript locator: mult.tex 293–441.

They enter the formalization only through the numerical inequalities they produce for the
three varieties compared in Lemma A.5; see `HilbertComparison` below. -/

/-- Hypothesis structure: the inequalities Lemma A.5 extracts from Lemma A.4 (mult.tex
476–489) at the stable scale `b`, `m = c b`, for `V` of dimension `n - r` and the component
`E` of dimension `n - s` (`s < r`):
`deg E · C(m - n b + (n-s), n-s) ≤ h_E(m) ≤ h_V(m) ≤ deg V · C(m + (n-r), n-r)`. -/
structure HilbertComparison (n r s b m degV degE : ℕ) : Prop where
  chain : degE * Nat.choose (m - n * b + (n - s)) (n - s) ≤ degV * Nat.choose (m + (n - r)) (n - r)

/-- Hypothesis structure: the inequalities used to show `d = n - r` is impossible in Lemma A.5
(mult.tex 476–481): `V`, `W` components at scale `b` with equal Hilbert functions at `m`,
`(deg V + deg W) · C(m - nb + d, d) ≤ h_{V∪W}(m) = h_V(m) = h_W(m) ≤ min(deg V, deg W) · C(m+d, d)`. -/
structure UnionComparison (n d b m degV degW : ℕ) : Prop where
  chain : (degV + degW) * Nat.choose (m - n * b + d) d ≤ min degV degW * Nat.choose (m + d) d

end MahlerII.Assumptions
