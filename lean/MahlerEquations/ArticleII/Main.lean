import CandidateII.Principal
import CandidateII.Zeros.Opening

/-!
# The principal theorems of Article II, in one file

Each theorem below restates a result of the article, with its number, name and label, in the
order of the article, except that Remark 4.5 follows the Main Theorem and the example of Section 1.6
follows Theorem 5.6. The proofs only call the development. To check a statement, compare it with the PDF;
the proofs need not be read.

The test on zeros of page 2 and the holomorphic solution of (1.2) are at the end. Statements of the article that this file does not restate:
the other examples, Sections 2 and 3 except Proposition 2.4, Section 5 except Corollaries 5.1 and 5.2 and Theorem 5.6, and Section 6.
`Results.lean` names those that are proved as printed. `COVERAGE.md` lists every statement with its status.

In the comments of each theorem:

* "Uses:" says whether the proof depends on the commutative algebra (Hilbert functions, affine
  dimension) taken from OpenAI's Lean library. It is proved code, not a hypothesis. No theorem of this
  file has an unproved hypothesis that is not printed in the article.
* "Difference:" marks each point where the formal statement is not literally the printed one.

## How to read the statements

`q`, `ℓ`, `n`, `j`, `r`, `s`, `α` are those of the article. `AlgebraicIndependent K x` is algebraic
independence over `K` of a family `x`; a family indexed by a product of types runs over all its indices.
`iteratedDeriv j U` is the `j`-th derivative, `ball 0 1` the open unit disc of `ℂ`,
`DifferentiableOn ℂ U (ball 0 1)` says that `U` is holomorphic there. `algebraMap K ℂ` is the inclusion
of `K` in `ℂ`. `Algebra.trdeg K L` is the transcendence degree, `IntermediateField.adjoin K S` the field
`K(S)`, `RingHom.ker (aeval u)` the ideal `I_K(u)` of the polynomials that vanish at `u`.
`PadicAlgCl ℓ` is `ℚ̄_ℓ` with its norm, `AlgebraicClosure (ZMod ℓ)` is `𝔽̄_ℓ`. An index `z` of an
observation is a tuple `(b, g, n, j, r, s)`; `z.val.1` is `b`.

## Glossary

Paths are relative to `development/`.

The equations (Section 1.1).
* `Data ℓ q I G` (`article-two/Core/Frozen.lean` 11): the data of Section 1.1. `I` is the set of indices `c`, `G c` the set
  of inputs. Fields `A`, `B`, `D`; `more c` is `I_c`; `P c d` is `P_{c,d}`; the input `g` is
  `p/(1-z^a)^b`; `ok` holds the printed conditions: coefficients in `ℤ_(ℓ)`, `d > 1` and `(d, qℓ) = 1` for
  `d ∈ I_c`, `p(0) = 0`, `a, b ≥ 1`. "Nonempty" for the set of inputs is the assumption `Nonempty (G c)`.
* `Germ K` (`article-two/Core/Frozen.lean` 52): power series in `z`, `u`, `η` over `K`, `K[[z]][[u]][[η]]`.
* `solves t c (v,w) g F` (`article-two/Core/Frozen.lean` 68): `F` is the solution of (1.2), as a series in `z` and in the
  increments `u`, `η` of `v`, `w`. Spelled out in `solves_iff`.
* `constP K p`, `subst d F` (`article-two/Core/Frozen.lean` 55, 66): the polynomial `p(z)` as such a series; `F(z^d)`.
* `hassePair r s F` (`article-two/Core/Euler.lean` 63): the coefficient `F^{[r,s]} = [u^r η^s] F`, a series in `z`.
* `theta` (`article-two/Core/Euler.lean` 11): `θ = z d/dz`; `theta^[j]` is its `j`-th iterate.

The hypotheses (Sections 1.2 and 1.3).
* `tests C t` (`article-two/Core/Frozen.lean` 34): line 35 is the standing condition, line 36 the nonvanishing in (R1),
  lines 37-38 the comparison in (R1), lines 42-43 (R2)(a), lines 44-45 (R2)(b), lines 46-50 (R3). Spelled
  out in `residual_hypotheses_iff`, with the auxiliary `red`, `rf`, `sig`, `valid`, `cob`, `divA`
  (`article-two/Core/Frozen.lean` 24-33).
* `weight t c (v,w) d` (`article-two/Core/Frozen.lean` 57): the weight `a_d`: `A_c + w D_c` for `d = 1`, `v B_c` for `d = ℓ`,
  `ℓ P_{c,d}` for `d ∈ I_c`.
* `vertex` (`article-two/Core/Frozen.lean` 72): `d` is a letter and a vertex. Spelled out in `vertex_iff`.
* `Block N` (`article-two/Core/Frozen.lean` 76): an index `c` with one of its chosen nodes, `N c` being the set of them.
* `pivot t N α H b` (`article-two/Core/Frozen.lean` 79): condition (1.3) at the point `α^{q^H}`. Spelled out in `pivot_iff`.

The observations (Section 1.3).
* `Index q G N` (`article-two/Core/Frozen.lean` 82): the tuples `(b, g, n, j, r, s)` with `n ≥ 1`, `(n,q) = 1`.
* `valAt N α F H z` (`article-two/Core/Frozen.lean` 104 in `ℂ`, `article-two/Core/Defs181.lean` 8 in `Ω`): the number
  `(θ^j F^{[r,s]})(α^{q^H n})`, a sum of a series. Spelled out in `value_iff` and `value_at_place_iff`. The series converges
  absolutely (`II181.valAtSummable`, `article-two/Core/Jets181.lean` 72).
* `row t N α h z` (`article-two/Core/Frozen.lean` 89): the equation (1.2), differentiated as `z` prescribes, at the level `h`:
  the constant term and the coefficients of the observations at the level `h + 1`.
* `advance` (`article-two/Core/Transport.lean` 55): the composition of a given number of successive such rows.

The constant equations (Section 5.3).
* `ConstEq ℓ q` (`extensions/CandidateII/Mixed/Tower.lean` 28): one weight operator `S = a + b V_ℓ + ℓ ∑_{d ∈ I} c_d V_d`, with `a, b`
  units of `ℤ_(ℓ)`, `d > 1` and `(d, qℓ) = 1` for `d ∈ I`, and `c_d ∈ ℤ_(ℓ)`.
* `ConstEq.symbol` (`extensions/CandidateII/Mixed/Tower.lean` 40): `S` as an element of the polynomial ring of the `V_p`: the coefficient
  of each `V_d`.
* `CandidateII.Mixed.theta` (`extensions/CandidateII/Mixed/Dirichlet.lean` 47): the coefficients of `Θ_{0,1} = z/(1-z)`. It is not the
  operator `theta` above.
* `W q S` (`extensions/CandidateII/Mixed/Tower.lean` 106): the coefficients of the solution of `W = Θ_{0,1} + V_q S W`. Spelled out in
  `constant_weight_equation`, with `toSeries`, `dilate` (`extensions/CandidateII/Mixed/Dirichlet.lean` 255, 269).
* `ev f β` (`extensions/CandidateII/Mixed/Dirichlet.lean` 306): the sum `∑' k, f_k β^k`.
* `Qbar` (`extensions/CandidateII/Bridge/Corollaries.lean` 230): the field `K = ℚ̄ ⊂ ℂ` of the article.
-/

set_option autoImplicit false

open MvPolynomial II105 II106
open CandidateII.Bridge (Qbar)
open CandidateII.Mixed (ConstEq)
open scoped Matrix

noncomputable section
namespace MahlerEquations.ArticleII

/-! ## The abstract and the two corollaries of Section 1 -/

section Opening
open Metric (ball)

/-- **Abstract, first statement.** `U(0) = 0` and `U(z) = z/(1-z) + (1-z) U(z²) + U(z⁶)`. For every
nonzero algebraic `α` in the open unit disc the values of `U` and of all its derivatives at
`α, α³, α⁵, …` are jointly algebraically independent.

Uses: OpenAI library. -/
theorem opening_series_algebraicIndependent :
    -- the function exists
    (∃ U : ℂ → ℂ, DifferentiableOn ℂ U (ball 0 1) ∧ U 0 = 0 ∧
      ∀ z, ‖z‖ < 1 → U z = z / (1 - z) + (1 - z) * U (z ^ 2) + U (z ^ 6)) ∧
    -- every such function has the stated property
    ∀ U : ℂ → ℂ, DifferentiableOn ℂ U (ball 0 1) → U 0 = 0 →
      (∀ z, ‖z‖ < 1 → U z = z / (1 - z) + (1 - z) * U (z ^ 2) + U (z ^ 6)) →
      ∀ α : ℂ, IsAlgebraic ℚ α → α ≠ 0 → ‖α‖ < 1 →
        AlgebraicIndependent Qbar
          (fun u : {n : ℕ // Odd n} × ℕ => iteratedDeriv u.2 U (α ^ u.1.val)) :=
  CandidateII.Principal.abstract_statement

/-- **Corollary 1.1** (Two substitutions; label `ex:universal`). `ℓ` is prime, `q ≥ 2` is prime to `ℓ` and
`U(z) = z/(1-z) + (1-z) U(z^q) + U(z^{qℓ})`, `U(0) = 0`. The numbers `U^{(j)}(α^n)`, `j ≥ 0`, `n ≥ 1`,
`(n,q) = 1`, are algebraically independent.

Uses: OpenAI library.
Difference: the derivatives are the ordinary ones; the paper prints `θ^j U`, `θ = z d/dz`, and says that
ordinary derivatives give the same conclusion. The form with `θ^j` is `CandidateII.Bridge.cor11_euler`.
The solution exists: `CandidateII.Bridge.exists_universal`, `disc_universal`.
Difference: `U` is any holomorphic function on the open unit disc with this equation and `U(0) = 0`; the
paper takes the solution in `zℤ[[z]]`, whose sum is such a function. -/
theorem universal_example_algebraicIndependent {q ℓ : ℕ} (hℓ : ℓ.Prime) (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U (ball 0 1)) (hU0 : U 0 = 0)
    (eqU : ∀ z, ‖z‖ < 1 → U z = z / (1 - z) + (1 - z) * U (z ^ q) + U (z ^ (q * ℓ)))
    {α : ℂ} (alg : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hα1 : ‖α‖ < 1) :
    AlgebraicIndependent Qbar
      (fun u : {n : ℕ // 0 < n ∧ Nat.Coprime n q} × ℕ => iteratedDeriv u.2 U (α ^ u.1.val)) :=
  CandidateII.Principal.corollary_1_1 hℓ hq hqℓ hU hU0 eqU alg hα0 hα1

/-- **Corollary 1.2** (Different equations at one point; label `ext:example`). For `c, e ≥ 1`,
`(c,6) = 1`, with `Σ_c = 1 + z + ⋯ + z^{c-1}`,
`G_{c,e}(z) = z/(1-z)^e + (1+2z) Σ_c(z)² G_{c,e}(z²) + (1+z^c) G_{c,e}(z⁶)` and `G_{c,e}(0) = 0`. The
numbers `G_{c,e}^{(j)}(α^n)` over all `c, e`, all odd `n` and all `j ≥ 0` are algebraically independent; in
particular the values `G_{c,e}(2/3)` are.

Uses: OpenAI library.
Difference: ordinary derivatives and holomorphic solutions, as in `universal_example_algebraicIndependent`. The form with `θ^j` is
`CandidateII.Bridge.cor12_euler`.
The solutions exist: `CandidateII.Bridge.exists_family`, `disc_family`. -/
theorem weighted_example_algebraicIndependent
    {G : {c : ℕ // 0 < c ∧ Nat.Coprime c 6} → {e : ℕ // 0 < e} → ℂ → ℂ}
    (hG : ∀ c e, DifferentiableOn ℂ (G c e) (ball 0 1)) (hG0 : ∀ c e, G c e 0 = 0)
    (eqG : ∀ (c : {c : ℕ // 0 < c ∧ Nat.Coprime c 6}) (e : {e : ℕ // 0 < e}) (z : ℂ), ‖z‖ < 1 →
      G c e z = z / (1 - z) ^ e.val
        + (1 + 2 * z) * (∑ r ∈ Finset.range c.val, z ^ r) ^ 2 * G c e (z ^ 2)
        + (1 + z ^ c.val) * G c e (z ^ 6)) :
    (∀ {α : ℂ}, IsAlgebraic ℚ α → α ≠ 0 → ‖α‖ < 1 →
      AlgebraicIndependent Qbar
        (fun u : ({c : ℕ // 0 < c ∧ Nat.Coprime c 6} × {e : ℕ // 0 < e} × {n : ℕ // Odd n}) × ℕ =>
          iteratedDeriv u.2 (G u.1.1 u.1.2.1) (α ^ u.1.2.2.val))) ∧
    AlgebraicIndependent Qbar
      (fun u : {c : ℕ // 0 < c ∧ Nat.Coprime c 6} × {e : ℕ // 0 < e} => G u.1 u.2 (2 / 3)) :=
  CandidateII.Principal.corollary_1_2 hG hG0 eqG

end Opening

/-! ## The setting of the Main Theorem: the definitions, spelled out

`K` is an algebraic closure of `ℚ`. The statements of this section only unfold definitions; no
theorem below uses them. -/

section Setting

variable {K : Type} [Field K] [CharZero K]
variable {q ℓ : ℕ} {I : Type} {G : I → Type} (t : Data ℓ q I G)

/-- **The equation (1.2)** (label `ext:system`) for the index `c`, the node `(v,w)` and the input
`g = p/(1-z^a)^b`, multiplied by `(1-z^a)^b`. `F` is a power series in `z`, `u`, `η`, the Taylor expansion of
the solution at the parameters `(v+u, w+η)`:
`F = g + (A + (w+η) D) F(z^q) + (v+u) B F(z^{qℓ}) + ℓ ∑_{d ∈ I_c} P_d F(z^{qd})`, `F(0) = 0`. -/
theorem solves_iff [Fact ℓ.Prime] (c : I) (v w : K) (g : G c) (F : Germ K) :
    solves t c (v, w) g F ↔
      let const : K → Germ K := fun x => PowerSeries.C (PowerSeries.C (PowerSeries.C x))
      let u : Germ K := PowerSeries.C PowerSeries.X
      let η : Germ K := PowerSeries.X
      -- every coefficient `[u^r η^s] F` vanishes at `z = 0`
      (∀ r s, PowerSeries.coeff 0 (hassePair r s F) = 0) ∧
      constP K ((1 - Polynomial.X ^ t.a c g) ^ t.b c g) *
        (F - ((constP K (t.A c) + (const w + η) * constP K (t.D c)) * subst q F
          + (const v + u) * constP K (t.B c) * subst (q * ℓ) F
          + const ℓ * ∑ d ∈ t.more c, constP K (t.P c d) * subst (q * d) F)) =
      constP K (t.p c g) :=
  CandidateII.Principal.equation_1_2 (ℓ := ℓ) t c v w g F

/-- **The hypotheses of Section 1.2** (label `main:tests`), over `𝔽̄_ℓ`: the standing condition and
(R1)-(R3). `red C p` is the reduction of `p`, `rf` the inclusion of `C[X]` in `C(X)`, `sig q f = f(X^q)`,
`valid ℓ q m` says `m ≥ 1`, `(m, qℓ) = 1`; `divA t c m (y) = ord_{y^m} Ā_c`, that is `P_m d_c`; `cob q d` says
that the class `[d]` is zero, `d = P_q u - u` for a finitely supported `u : C^× → ℚ`. -/
theorem residual_hypotheses_iff (C : Type) [Field C] : tests C t ↔
    -- standing condition: `Ā_c B̄_c D̄_c ≠ 0`
    (∀ c, red C (t.A c) * red C (t.B c) * red C (t.D c) ≠ 0) ∧
    -- (R1), the classes `[P_m d_c]` are nonzero
    (∀ c m, valid ℓ q m → ¬ cob q (divA t c m : Cˣ → ℚ)) ∧
    -- (R1), no two of them are positive rational multiples of one another
    (∀ c m c' m', valid ℓ q m → valid ℓ q m' → (c, m) ≠ (c', m') → ∀ r : ℚ, 0 < r →
      ¬ cob q (fun y : Cˣ => divA t c m y - r * divA t c' m' y)) ∧
    ∀ c, let A := rf (red C (t.A c))
         let B := rf (red C (t.B c))
         let D := rf (red C (t.D c))
      -- (R2)(a)
      (¬ ∃ u v : RatFunc C, sig q u - u = D / A ∧
        sig q v - A ^ (ℓ - 1) * v = B / A * (u - (sig q u) ^ ℓ)) ∧
      -- (R2)(b)
      (∀ n : Fin ℓ, ¬ ∃ f : RatFunc C, (q : RatFunc C) * sig q f - f =
        rf (Polynomial.X * Polynomial.derivative (red C (t.A c))) / A + (n.val : RatFunc C)) ∧
      -- (R3)
      (∀ s : Finset (G c), ∀ lam : G c → C, (∃ g ∈ s, lam g ≠ 0) →
        ¬ ∃ f : RatFunc C, f.denom.eval 0 ≠ 0 ∧ f.num.eval 0 = 0 ∧
          f - A * sig q f - B * (sig q f) ^ ℓ =
            ∑ g ∈ s, rf (Polynomial.C (lam g) * red C (t.p c g)) /
              rf ((1 - Polynomial.X ^ t.a c g) ^ t.b c g)) :=
  CandidateII.Principal.hypotheses_1_2 t C

/-- **The pivot condition (1.3)** (label `main:pivot`) at the point `α^{q^H}`, for one index and node. -/
theorem pivot_iff (N : I → Set (K × K)) (α : K) (H : ℕ) (b : Block N) : pivot t N α H b ↔
    ∀ i : ℕ, ∃ d, vertex t b.1 b.2.val d ∧
      ∀ n : ℕ, 0 < n → Nat.Coprime n q → (weight t b.1 b.2.val d).eval (α ^ (q ^ (H + i) * n)) ≠ 0 :=
  CandidateII.Principal.pivot_1_3 t N α H b

/-- **Vertices** (Section 1.3): `d` is a letter (its weight at the node is not zero) and some
additive functional of the exponent vector takes at `d` a value larger than at every other letter. For a
finite set of vectors this characterizes the vertices of the convex hull. -/
theorem vertex_iff (c : I) (x : K × K) (d : ℕ) : vertex t c x d ↔
    d ∈ insert 1 (insert ℓ (t.more c)) ∧ weight t c x d ≠ 0 ∧
    ∃ h : ℕ → ℝ, (∀ a b, 0 < a → 0 < b → h (a * b) = h a + h b) ∧
      ∀ e ∈ insert 1 (insert ℓ (t.more c)), weight t c x e ≠ 0 → e ≠ d → h e < h d :=
  CandidateII.Principal.vertex_def t c x d

omit [CharZero K] in
/-- **The observed numbers** `(θ^j F^{[r,s]}_{c,g;v,w})(α^{q^H n})`, as sums of series. Here `b` is the pair
of `c` and a node, and `F b g` is the solution. -/
theorem value_iff [Fact ℓ.Prime] [Algebra K ℂ] (N : I → Set (K × K)) (α : K) (F : ∀ b : Block N, G b.1 → Germ K)
    (H : ℕ) (b : Block N) (g : G b.1) (n j r s : ℕ) (h : 0 < n ∧ Nat.Coprime n q) :
    II106.valAt (q := q) N α F H ⟨⟨b, g, n, j, r, s⟩, h⟩ =
      ∑' k : ℕ, algebraMap K ℂ (PowerSeries.coeff k (theta^[j] (hassePair r s (F b g)))) *
        algebraMap K ℂ α ^ (q ^ H * n * k) :=
  CandidateII.Principal.value_def (ℓ := ℓ) N α F H b g n j r s h

omit [CharZero K] in
/-- **The observed numbers at any place**: the same sums of series in a normed field `Ω` with a map
`K → Ω`, as used in Remark 4.5 and in Theorem 5.6. For `Ω = ℂ` they are the numbers of `value_iff`. -/
theorem value_at_place_iff [Fact ℓ.Prime] {Ω : Type} [NormedField Ω] [Algebra K Ω] (N : I → Set (K × K)) (α : K)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (H : ℕ) (b : Block N) (g : G b.1) (n j r s : ℕ) (h : 0 < n ∧ Nat.Coprime n q) :
    II181.valAt (q := q) N Ω α F H ⟨⟨b, g, n, j, r, s⟩, h⟩ =
      ∑' k : ℕ, algebraMap K Ω (PowerSeries.coeff k (theta^[j] (hassePair r s (F b g)))) *
        algebraMap K Ω α ^ (q ^ H * n * k) :=
  CandidateII.Principal.value_def_place (ℓ := ℓ) N α F H b g n j r s h

end Setting

/-! ## The Main Theorem -/

section Main

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
variable {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type} [∀ c, Nonempty (G c)]

/-- **Main Theorem, independence** (Independence and rank at algebraic points; label `ext:class`, first
assertion). The numbers `(θ^j F^{[r,s]}_{c,g;v,w})(α^n)`, `n ≥ 1`, `(n,q) = 1`, `j,r,s ≥ 0`, over all
indices, inputs and chosen nodes, are algebraically independent over `K`.

Uses: OpenAI library (through Theorem A.1).
Difference: `K` is any algebraic closure of `ℚ` with a map to `ℂ`; the paper has `K ⊂ ℂ`.
Difference: `F` is the formal solution, a power series in `z` and in the increments of the parameters. In the paper
`F^{[r,s]}` is a Taylor coefficient of the solution that is holomorphic in `z` and the parameters. That solution exists and is unique, and its
Taylor coefficients give the same numbers: `holomorphic_solution_exists`, `solution_unique_at_fixed_parameters` and
`value_of_holomorphic_solution`. `independence_for_holomorphic_solutions` and `rank_for_holomorphic_solutions` are the two
assertions for that solution.
The form with ordinary derivatives in `z` is `CandidateII.Bridge.main_ordinary`. -/
theorem independence_with_pivot [Algebra K ℂ]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    -- the polynomials and the inputs, with the standing condition and (R1)-(R3)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    -- the embedding `ȷ` and the chosen nodes `(v,w)`, all permitted: `|ȷ(v)| = 1`, `|ȷ(w)| < 1`
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    -- the solutions
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    -- the point
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1)
    -- the pivot condition (1.3) for each index and chosen node
    (piv : ∀ b : Block N, ∀ i : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
      (weight t b.1 b.2.val d).eval (α ^ (q ^ i * n)) ≠ 0) :
    AlgebraicIndependent K (fun z : Index q G N => II106.valAt N α F 0 z) :=
  CandidateII.Principal.main_theorem_independence hq hqℓ t residual j N permitted F eqF α hα0 hα1 piv

/-- **Main Theorem, rank at every point** (label `ext:class`, second assertion). `u_k` is the number
`(θ^j F^{[r,s]}_{c,g;v,w})(α^{q^i n})` with `i = i_k` and `(c, v, w, g, n, j, r, s) = z_k`. There is `H ≥ max i_k`
with the pivot condition at `α^{q^H}` for the indices and nodes of the list; for any such `H` the
equations give `u = b + M ξ`, and `trdeg_K K(u) = rank M`, `I_K(u) = (λ(Y - b) : λM = 0)`.

Uses: OpenAI library (through Theorem A.1).
Difference: `K` and `F` as in the first assertion. -/
theorem rank_and_ideal_without_pivot [Algebra K ℂ]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1)
    -- the finite list `u`
    (m : ℕ) (z : Fin m → Index q G N) (i : Fin m → ℕ) :
    (∃ H, ∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) ∧
    ∀ H, (∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) →
      -- `ξ` is the list of the `d` observations `e a` at `α^{q^H}`; `b` and `M` have entries in `K`
      ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
        -- `ξ` involves only indices and nodes that occur in `u`
        (∀ a, ∃ k, (e a).val.1 = (z k).val.1) ∧
        -- `b` and `M` come from applying the equations and their derivatives `H - i_k` times to `u_k`
        (∀ k, let R := II105.advance (row t N α) (i k) (z k) (H - i k)
          b k = R.1 ∧ (∀ a, M k a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
        -- `u = b + M ξ`
        (∀ k, II106.valAt N α F (i k) (z k) =
          algebraMap K ℂ (b k) + ∑ a, algebraMap K ℂ (M k a) * II106.valAt N α F H (e a)) ∧
        -- the transcendence degree
        Algebra.trdeg K (IntermediateField.adjoin K
          (Set.range fun k => II106.valAt N α F (i k) (z k))) = M.rank ∧
        -- the ideal of relations
        RingHom.ker (aeval (R := K) fun k => II106.valAt N α F (i k) (z k)) =
          Ideal.span {p | ∃ lam : Fin m → K, M.transpose *ᵥ lam = 0 ∧
            p = ∑ k, C (lam k) * (X k - C (b k))} :=
  CandidateII.Principal.main_theorem_rank hq hqℓ t residual j N permitted F eqF α hα0 hα1 m z i

/-- **Remark 4.5** (Other contracting places; label `core:places`): the Main Theorem, both assertions, at a
finite place, for the values in `Ω`. For an infinite place the two theorems above apply, since the map
`K → ℂ` is arbitrary there.

Uses: OpenAI library (through Theorem A.1).
Difference: the paper takes the completion `ℂ_v` for a place `v` of a number field `E`; here `Ω` is any
complete ultrametric normed field extension of `ℚ_p`, `p` any prime, with a map `K → Ω`.
Difference: `F` is the formal solution, as in the Main Theorem; the values are the sums in `Ω` of its coefficients `F^{[r,s]}`, power series in `z` over `K`.
The last clause of the remark, Corollary 5.1 at these places, is `lifting_of_relations_at_finite_place`. -/
theorem main_theorem_at_finite_place {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    -- the point: `0 < |α|_v < 1`
    (α : K) (hα0 : 0 < ‖algebraMap K Ω α‖) (hα1 : ‖algebraMap K Ω α‖ < 1) :
    -- independence
    ((∀ b : Block N, ∀ i : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
        (weight t b.1 b.2.val d).eval (α ^ (q ^ i * n)) ≠ 0) →
      AlgebraicIndependent K (fun z : Index q G N => II181.valAt N Ω α F 0 z)) ∧
    -- rank at every point
    ∀ (m : ℕ) (z : Fin m → Index q G N) (i : Fin m → ℕ),
      (∃ H, ∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) ∧
      ∀ H, (∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) →
        ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
          (∀ a, ∃ k, (e a).val.1 = (z k).val.1) ∧
          (∀ k, let R := II105.advance (row t N α) (i k) (z k) (H - i k)
            b k = R.1 ∧ (∀ a, M k a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
          (∀ k, II181.valAt N Ω α F (i k) (z k) =
            algebraMap K Ω (b k) + ∑ a, algebraMap K Ω (M k a) * II181.valAt N Ω α F H (e a)) ∧
          Algebra.trdeg K (IntermediateField.adjoin K
            (Set.range fun k => II181.valAt N Ω α F (i k) (z k))) = M.rank ∧
          RingHom.ker (aeval (R := K) fun k => II181.valAt N Ω α F (i k) (z k)) =
            Ideal.span {f | ∃ lam : Fin m → K, M.transpose *ᵥ lam = 0 ∧
              f = ∑ k, C (lam k) * (X k - C (b k))} :=
  CandidateII.Principal.remark_4_5_finite (p := p) hq hqℓ t residual j N permitted F eqF α hα0 hα1

end Main

/-- The fields `ℂ_p` satisfy the hypotheses on `Ω` in `main_theorem_at_finite_place` and `mixed_weights_at_finite_place`. -/
example (p : ℕ) [Fact p.Prime] : CompleteSpace ℂ_[p] ∧ IsUltrametricDist ℂ_[p] ∧
    Nonempty (NormedAlgebra ℚ_[p] ℂ_[p]) :=
  ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩

/-! ## Proposition 2.4 -/

/-- **Proposition 2.4** (Nonvanishing of the divisor classes; label `loc:nonzero`), for the index `c`.
`cob q (divA t c m)` says `[P_m d_c] = 0`, and `sig m f = f(x^m)`; see `residual_hypotheses_iff`.

Uses: none.
Difference: every `m ≥ 1` is allowed; the paper takes `m` prime to `qℓ` in (i) and prime to `ℓ` in (ii)
and in the last assertion.
Difference: of the standing condition only `Ā_c ≠ 0` is assumed, and (i) does not need it. -/
theorem divisor_class_nonvanishing {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    {I : Type} {G : I → Type} (t : Data ℓ q I G) (c : I)
    {k : Type} [Field k] [CharP k ℓ] [IsAlgClosed k] :
    -- (i)
    (∀ m m' : ℕ, 0 < m → 0 < m' →
      (cob q (divA t c m : kˣ → ℚ) ↔ cob q (divA t c m' : kˣ → ℚ))) ∧
    (red k (t.A c) ≠ 0 →
      -- (ii)
      (∀ m : ℕ, 0 < m → cob q (divA t c m : kˣ → ℚ) →
        ∃ (n : Fin ℓ) (f : RatFunc k), (q : RatFunc k) * sig q f - f =
          sig m (rf (Polynomial.X * Polynomial.derivative (red k (t.A c))) / rf (red k (t.A c)))
            + (n.val : RatFunc k)) ∧
      -- (R2)(b) implies `[P_m d_c] ≠ 0`
      ((∀ n : Fin ℓ, ¬ ∃ f : RatFunc k, (q : RatFunc k) * sig q f - f =
          rf (Polynomial.X * Polynomial.derivative (red k (t.A c))) / rf (red k (t.A c))
            + (n.val : RatFunc k)) →
        ∀ m : ℕ, 0 < m → ¬ cob q (divA t c m : kˣ → ℚ))) :=
  CandidateII.Principal.proposition_2_4 (ℓ := ℓ) hq hqℓ t c

/-! ## Corollary 5.1 -/

section Lifting
open II183 (reg sp germ Ends)

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
variable {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type}

/-- **The rational functions regular at `0` and at `α`**, as used in `lifting_of_relations`: an element of
`reg α` is a pair `(f, x)`, where `f` is the power series of a fraction `P/Q` with `Q(0) ≠ 0`,
`Q(α) ≠ 0`, and `x = P(α)/Q(α)`. `germ α` is the first component and `sp α` the second. -/
theorem regular_value_iff {K : Type} [Field K] (α : K) (f : PowerSeries K) (x : K) : (f, x) ∈ reg α ↔
    ∃ P Q : Polynomial K, Q.eval 0 ≠ 0 ∧ Q.eval α ≠ 0 ∧
      (Q : PowerSeries K) * f = P ∧ Q.eval α * x = P.eval α :=
  CandidateII.Principal.reg_def α f x

/-- **Corollary 5.1** (Lifting within the observed system; label `ext:lift`), at an infinite place: the map
`K → ℂ` is arbitrary. `u_k` is the function `(θ^j F^{[r,s]}_{c,g;v,w})(z^{q^i n})` with `i = i_k` and
`(c, v, w, g, n, j, r, s) = z_k`. If `P(u(α)) = 0`, then for some `H > max i_k` there is a polynomial `Q` in the
variables `Y_k` and one variable for each descendant `d` of the list at the level `H`, with
coefficients regular at `α`, of the same total degree as `P`, whose specialization at `α` is `P(Y)` and
which vanishes at the functions. A descendant of `z_k` has the same `c`, `v`, `w`, `g`, a label divisible by `n_k`
and orders `j`, `r`, `s` not larger than those of `z_k`.

Uses: OpenAI library (through Theorem A.1).
Difference: `K` as in `independence_with_pivot`.
Difference: the functions are power series. -/
theorem lifting_of_relations [Algebra K ℂ]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1)
    -- the finite list `u`
    (m : ℕ) (z : Fin m → Index q G N) (i : Fin m → ℕ)
    -- a relation at `α`
    (P : MvPolynomial (Fin m) K) (vanishes : aeval (fun k => II181.valAt N ℂ α F (i k) (z k)) P = 0) :
    -- the function of the observation `(b, g, n, j, r, s)` at the level `h`
    let u : ℕ → Index q G N → PowerSeries K := fun h x =>
      PowerSeries.expand (q ^ h * x.val.2.2.1) (Nat.mul_ne_zero (by positivity) x.property.1.ne')
        (theta^[x.val.2.2.2.1] (hassePair x.val.2.2.2.2.1 x.val.2.2.2.2.2 (F x.val.1 x.val.2.1)))
    ∃ H, (∀ k, i k < H) ∧
      -- the descendants
      (∀ d : Ends t N z i H, ∃ k,
        (⟨d.val.val.1, d.val.val.2.1⟩ : Σ b : Block N, G b.1) = ⟨(z k).val.1, (z k).val.2.1⟩ ∧
        (z k).val.2.2.1 ∣ d.val.val.2.2.1 ∧ d.val.val.2.2.2.1 ≤ (z k).val.2.2.2.1 ∧
        d.val.val.2.2.2.2.1 ≤ (z k).val.2.2.2.2.1 ∧ d.val.val.2.2.2.2.2 ≤ (z k).val.2.2.2.2.2) ∧
      -- the functional relation
      ∃ Q : MvPolynomial (Fin m ⊕ Ends t N z i H) (reg α),
        Q.totalDegree = P.totalDegree ∧
        MvPolynomial.map (sp α).toRingHom Q = rename Sum.inl P ∧
        eval₂ (germ α).toRingHom (Sum.elim (fun k => u (i k) (z k)) (fun d => u H d.val)) Q = 0 :=
  CandidateII.Principal.corollary_5_1 hq hqℓ t residual j N permitted F eqF α hα0 hα1 m z i P vanishes

/-- **Corollary 5.1** (label `ext:lift`) at a finite place, as Remark 4.5 states.

Uses: OpenAI library (through Theorem A.1).
Difference: `Ω` as in `main_theorem_at_finite_place`; the functions are power series. -/
theorem lifting_of_relations_at_finite_place {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K Ω α‖) (hα1 : ‖algebraMap K Ω α‖ < 1)
    -- the finite list `u`
    (m : ℕ) (z : Fin m → Index q G N) (i : Fin m → ℕ)
    -- a relation at `α`
    (P : MvPolynomial (Fin m) K) (vanishes : aeval (fun k => II181.valAt N Ω α F (i k) (z k)) P = 0) :
    -- the function of the observation `(b, g, n, j, r, s)` at the level `h`
    let u : ℕ → Index q G N → PowerSeries K := fun h x =>
      PowerSeries.expand (q ^ h * x.val.2.2.1) (Nat.mul_ne_zero (by positivity) x.property.1.ne')
        (theta^[x.val.2.2.2.1] (hassePair x.val.2.2.2.2.1 x.val.2.2.2.2.2 (F x.val.1 x.val.2.1)))
    ∃ H, (∀ k, i k < H) ∧
      -- the descendants
      (∀ d : Ends t N z i H, ∃ k,
        (⟨d.val.val.1, d.val.val.2.1⟩ : Σ b : Block N, G b.1) = ⟨(z k).val.1, (z k).val.2.1⟩ ∧
        (z k).val.2.2.1 ∣ d.val.val.2.2.1 ∧ d.val.val.2.2.2.1 ≤ (z k).val.2.2.2.1 ∧
        d.val.val.2.2.2.2.1 ≤ (z k).val.2.2.2.2.1 ∧ d.val.val.2.2.2.2.2 ≤ (z k).val.2.2.2.2.2) ∧
      -- the functional relation
      ∃ Q : MvPolynomial (Fin m ⊕ Ends t N z i H) (reg α),
        Q.totalDegree = P.totalDegree ∧
        MvPolynomial.map (sp α).toRingHom Q = rename Sum.inl P ∧
        eval₂ (germ α).toRingHom (Sum.elim (fun k => u (i k) (z k)) (fun d => u H d.val)) Q = 0 :=
  CandidateII.Principal.corollary_5_1_finite (p := p) hq hqℓ t residual j N permitted F eqF α hα0 hα1 m z i P vanishes

end Lifting

/-! ## Corollary 5.2 -/

section Differential

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ]
variable {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type}

/-- **Corollary 5.2** (Differential independence; label `core:hyper`). Under the residual hypotheses and
at permitted nodes, the functions `(θ^j F^{[r,s]}_{c,g;v,w})(z^n)`, `(n,q) = 1`, are algebraically
independent over `ℂ(z)`.

Uses: OpenAI library (through Theorem A.1).
Difference: the functions are power series, and `ℂ(z)` is the subfield generated by `z` over `ℂ` in the
field of fractions of `ℂ[[z]]`. -/
theorem functions_algebraicIndependent (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g)) :
    let ι : PowerSeries ℂ →+* FractionRing (PowerSeries ℂ) := algebraMap _ _
    AlgebraicIndependent (IntermediateField.adjoin ℂ {ι PowerSeries.X})
      (fun z : Index q G N =>
        -- `z` is the tuple `(b, g, n, j, r, s)`, `b` an index with a node
        let n := z.val.2.2.1
        let j := z.val.2.2.2.1
        let r := z.val.2.2.2.2.1
        let s := z.val.2.2.2.2.2
        ι (PowerSeries.map (algebraMap K ℂ) (PowerSeries.expand n z.property.1.ne'
          (theta^[j] (hassePair r s (F z.val.1 z.val.2.1)))))) :=
  CandidateII.Principal.corollary_5_2 hq hqℓ t residual j N permitted F eqF

/-- **Corollary 5.2, last sentence**: each solution is hypertranscendental. The derivatives `F, F', F'', …`
of one solution are algebraically independent over `ℂ(z)`; equivalently, no nonzero polynomial
`P(z, Y_0, Y_1, …)` over `ℂ` satisfies `P(z, F(z), F'(z), …) = 0` on the open unit disc.

Uses: OpenAI library (through Theorem A.1). -/
theorem hypertranscendental (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (b : Block N) (g : G b.1) :
    let ι : PowerSeries ℂ →+* FractionRing (PowerSeries ℂ) := algebraMap _ _
    -- as power series
    AlgebraicIndependent (IntermediateField.adjoin ℂ {ι PowerSeries.X})
      (fun n : ℕ => ι ((fun f : PowerSeries ℂ => PowerSeries.derivative f)^[n]
        (PowerSeries.map (algebraMap K ℂ) (hassePair 0 0 (F b g))))) ∧
    -- as functions on the disc
    ∀ P : MvPolynomial ℕ (Polynomial ℂ), P ≠ 0 →
      ∃ z : ℂ, ‖z‖ < 1 ∧ P.eval₂ (Polynomial.evalRingHom z) (fun n => iteratedDeriv n
        (fun x : ℂ => ∑' k : ℕ, algebraMap K ℂ (PowerSeries.coeff k (hassePair 0 0 (F b g))) * x ^ k)
        z) ≠ 0 :=
  CandidateII.Principal.corollary_5_2_hypertranscendental hq hqℓ t residual j N permitted F eqF b g

end Differential

/-! ## Theorem 5.6 and the example of Section 1.6 -/

section MixedWeights

open CandidateII.Mixed (ev W toSeries dilate)

/-- **The constant equations of Theorem 5.6**: `W = Θ_{0,1} + V_q S W` with
`S = a + b V_ℓ + ℓ ∑_{d ∈ I} c_d V_d`. `W q S` is the sequence of coefficients of the solution, `S.symbol d` the
coefficient of `V_d` in `S`, and `dilate d f = f(z^d)`. -/
theorem constant_weight_equation {K : Type} [Field K] [CharZero K] {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q)
    (hqℓ : Nat.Coprime q ℓ) (S : ConstEq ℓ q) :
    S.symbol = Finsupp.single 1 S.a + Finsupp.single ℓ S.b +
      ∑ d ∈ S.I, Finsupp.single d ((ℓ : ℚ) * S.c d) ∧
    toSeries (W q S.symbol : ArithmeticFunction K) = toSeries CandidateII.Mixed.theta +
      dilate q (∑ d ∈ S.symbol.support,
        PowerSeries.C (S.symbol d : K) * dilate d (toSeries (W q S.symbol))) ∧
    (1 - PowerSeries.X) * toSeries (CandidateII.Mixed.theta : ArithmeticFunction K) = PowerSeries.X :=
  CandidateII.Principal.equation_of_W (ℓ := ℓ) hq hqℓ S

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
variable {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type} [∀ c, Nonempty (G c)]

/-- **Theorem 5.6** (Mixed weights; label `mixed:weights`) at an infinite place: the map `K → ℂ` is
arbitrary. The numbers `W_i(α^n)` are `ev (W q (S i).symbol) (α^n) = ∑' k, (W_i)_k (α^n)^k`.

Uses: OpenAI library (through Theorem A.1).
Difference: `K` and `F` as in `independence_with_pivot`. -/
theorem mixed_weights [Algebra K ℂ]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1)
    -- the constant equations, `1 ≤ i ≤ r`
    (r : ℕ) (S : Fin r → ConstEq ℓ q) :
    -- (i): `u` is a finite list of numbers `W_i(α^n)`, `n ≥ 1`, and `u'` a list as in the rank assertion
    (∀ (m : ℕ) (c : Fin m → Fin r × ℕ), (∀ k, 0 < (c k).2) →
      ∀ (m' : ℕ) (z : Fin m' → Index q G N) (i : Fin m' → ℕ),
      let u : Fin m → ℂ := fun k =>
        ev (W q (S (c k).1).symbol : ArithmeticFunction K) (algebraMap K ℂ α ^ (c k).2)
      let u' : Fin m' → ℂ := fun k => II181.valAt N ℂ α F (i k) (z k)
      -- `I_K(u,u') = I_K(u) K[Y,Y'] + I_K(u') K[Y,Y']`
      RingHom.ker (aeval (R := K) (Sum.elim u u')) =
        Ideal.map (rename (R := K) Sum.inl) (RingHom.ker (aeval (R := K) u)) ⊔
        Ideal.map (rename (R := K) Sum.inr) (RingHom.ker (aeval (R := K) u')) ∧
      -- `trdeg_K K(u,u') = trdeg_K K(u) + trdeg_K K(u')`
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim u u'))) =
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range u)) +
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range u'))) ∧
    -- (ii): the weight operators `S_i` are distinct
    (Function.Injective (fun i => (S i).symbol) →
      AlgebraicIndependent K (fun x : Fin r × {n : ℕ // 0 < n ∧ ¬ q ∣ n} =>
        ev (W q (S x.1).symbol : ArithmeticFunction K) (algebraMap K ℂ α ^ x.2.val)) ∧
      -- under the pivot condition (1.3), together with the observations of the Main Theorem
      ((∀ b : Block N, ∀ i : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
          (weight t b.1 b.2.val d).eval (α ^ (q ^ i * n)) ≠ 0) →
        AlgebraicIndependent K (Sum.elim
          (fun x : Fin r × {n : ℕ // 0 < n ∧ ¬ q ∣ n} =>
            ev (W q (S x.1).symbol : ArithmeticFunction K) (algebraMap K ℂ α ^ x.2.val))
          (fun z : Index q G N => II181.valAt N ℂ α F 0 z)))) :=
  CandidateII.Principal.theorem_5_6_infinite hq hqℓ t residual j N permitted F eqF α hα0 hα1 r S

/-- **Theorem 5.6** (Mixed weights; label `mixed:weights`) at a finite place.

Uses: OpenAI library (through Theorem A.1).
Difference: `Ω` and `F` as in `main_theorem_at_finite_place`; the paper takes `ℂ_v`. -/
theorem mixed_weights_at_finite_place {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
    (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K))
    (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (eqF : ∀ b g, solves t b.1 b.2.val g (F b g))
    (α : K) (hα0 : 0 < ‖algebraMap K Ω α‖) (hα1 : ‖algebraMap K Ω α‖ < 1)
    (r : ℕ) (S : Fin r → ConstEq ℓ q) :
    -- (i)
    (∀ (m : ℕ) (c : Fin m → Fin r × ℕ), (∀ k, 0 < (c k).2) →
      ∀ (m' : ℕ) (z : Fin m' → Index q G N) (i : Fin m' → ℕ),
      let u : Fin m → Ω := fun k =>
        ev (W q (S (c k).1).symbol : ArithmeticFunction K) (algebraMap K Ω α ^ (c k).2)
      let u' : Fin m' → Ω := fun k => II181.valAt N Ω α F (i k) (z k)
      RingHom.ker (aeval (R := K) (Sum.elim u u')) =
        Ideal.map (rename (R := K) Sum.inl) (RingHom.ker (aeval (R := K) u)) ⊔
        Ideal.map (rename (R := K) Sum.inr) (RingHom.ker (aeval (R := K) u')) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim u u'))) =
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range u)) +
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range u'))) ∧
    -- (ii)
    (Function.Injective (fun i => (S i).symbol) →
      AlgebraicIndependent K (fun x : Fin r × {n : ℕ // 0 < n ∧ ¬ q ∣ n} =>
        ev (W q (S x.1).symbol : ArithmeticFunction K) (algebraMap K Ω α ^ x.2.val)) ∧
      ((∀ b : Block N, ∀ i : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
          (weight t b.1 b.2.val d).eval (α ^ (q ^ i * n)) ≠ 0) →
        AlgebraicIndependent K (Sum.elim
          (fun x : Fin r × {n : ℕ // 0 < n ∧ ¬ q ∣ n} =>
            ev (W q (S x.1).symbol : ArithmeticFunction K) (algebraMap K Ω α ^ x.2.val))
          (fun z : Index q G N => II181.valAt N Ω α F 0 z)))) :=
  CandidateII.Principal.theorem_5_6_finite (p := p) hq hqℓ t residual j N permitted F eqF α hα0 hα1 r S

end MixedWeights

section Example16
open Metric (ball)

/-- **The example of Section 1.6** (Constant and variable weights; label `main:twin`): `q = 2`, `ℓ = 3`,
`W_a(z) = z/(1-z) + a W_a(z²) + W_a(z⁶)`, `W_a(0) = 0`, `a = 1, 4, 7, …`. The numbers `W_a(α^n)` for all these `a`
and all odd `n` are algebraically independent together with the values and derivatives of the function `U`
of Corollary 1.1 at the odd powers of `α`.

Uses: OpenAI library.
Difference: ordinary derivatives and holomorphic solutions, as in `universal_example_algebraicIndependent`. -/
theorem mixed_example_algebraicIndependent {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U (ball 0 1)) (hU0 : U 0 = 0)
    (eqU : ∀ z, ‖z‖ < 1 → U z = z / (1 - z) + (1 - z) * U (z ^ 2) + U (z ^ 6))
    {W : {a : ℕ // a % 3 = 1} → ℂ → ℂ} (hW : ∀ a, DifferentiableOn ℂ (W a) (ball 0 1))
    (hW0 : ∀ a, W a 0 = 0)
    (eqW : ∀ a z, ‖z‖ < 1 → W a z = z / (1 - z) + a.val * W a (z ^ 2) + W a (z ^ 6))
    {α : ℂ} (alg : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hα1 : ‖α‖ < 1) :
    AlgebraicIndependent Qbar (Sum.elim
      (fun u : {a : ℕ // a % 3 = 1} × {n : ℕ // Odd n} => W u.1 (α ^ u.2.val))
      (fun u : {n : ℕ // Odd n} × ℕ => iteratedDeriv u.2 U (α ^ u.1.val))) :=
  CandidateII.Principal.example_1_6 hU hU0 eqU hW hW0 eqW alg hα0 hα1

/-- **The ranks (1.7) and the last statement of the example of Section 1.6** (labels `main:worked`,
`main:twin`). `F = F_{1,t}` with `t = 224/79`. The transcendence degree of `F(α), F(α⁴), F(α³⁶)` is `3` at `2/3`
and `2` at `-1/2`; adjoining `W_1(α)` and `W_4(α)` gives `5` and `4`.

Uses: OpenAI library.
Difference: holomorphic solutions, as in `universal_example_algebraicIndependent`. -/
theorem mixed_example_ranks {F W₁ W₄ : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0)
    (eqF : ∀ z, ‖z‖ < 1 → F z = z / (1 - z) + (1 + 224 / 79 * z) * F (z ^ 2) + (1 + z) * F (z ^ 6))
    (hW₁ : DifferentiableOn ℂ W₁ (ball 0 1)) (hW₁0 : W₁ 0 = 0)
    (eqW₁ : ∀ z, ‖z‖ < 1 → W₁ z = z / (1 - z) + W₁ (z ^ 2) + W₁ (z ^ 6))
    (hW₄ : DifferentiableOn ℂ W₄ (ball 0 1)) (hW₄0 : W₄ 0 = 0)
    (eqW₄ : ∀ z, ‖z‖ < 1 → W₄ z = z / (1 - z) + 4 * W₄ (z ^ 2) + W₄ (z ^ 6)) :
    let trdeg : Set ℂ → Cardinal := fun S => Algebra.trdeg Qbar (IntermediateField.adjoin Qbar S)
    let list : ℂ → Set ℂ := fun α => {F α, F (α ^ 4), F (α ^ 36)}
    (trdeg (list (2 / 3)) = 3 ∧ trdeg (list (-1 / 2)) = 2) ∧
      trdeg ({W₁ (2 / 3), W₄ (2 / 3)} ∪ list (2 / 3)) = 5 ∧
      trdeg ({W₁ (-1 / 2), W₄ (-1 / 2)} ∪ list (-1 / 2)) = 4 :=
  CandidateII.Principal.example_1_6_ranks hF hF0 eqF hW₁ hW₁0 eqW₁ hW₄ hW₄0 eqW₄

end Example16

/-! ## Theorem A.1 -/

section Multiplicity

/-- **Theorem A.1, the bound (A.1)** (Multiplicity estimate; labels `mult:estimate`, `mult:explicit`).
`E` is the field `C` of the paper. The variables of `P` and of `Ψ_i = d₀(x) Φ_{x,i}(Y)` are indexed by
`Option (Fin t)`: `none` is `x`, `some i` is `Y_i`.

Uses: OpenAI library.
Difference: the independence of the coordinates of `y` over `C(x)` is stated as the independence of
`x, y_1, …, y_t` over `C`, which is equivalent.
Difference: "characteristic zero or prime characteristic not dividing `q`" is stated as `q ≠ 0` in `C`,
which is equivalent. -/
theorem multiplicity_estimate {E : Type*} [Field E] [IsAlgClosed E] {q t D Δ : ℕ}
    (hq : 2 ≤ q) (char : (q : E) ≠ 0) (ht : 1 ≤ t) (hD : 2 ≤ D) (hΔ : 2 ≤ Δ)
    (y : Fin t → PowerSeries E)
    (indep : AlgebraicIndependent E (fun i : Option (Fin t) => i.elim PowerSeries.X y))
    -- the common denominator `d₀` and the polynomials `Ψ_i = d₀ Φ_{x,i}`
    (d₀ : Polynomial E) (Ψ : Fin t → MvPolynomial (Option (Fin t)) E)
    (hd₀ : d₀.coeff 0 ≠ 0) (deg_d₀ : d₀.natDegree ≤ Δ)
    (deg_x_d₀ : (Polynomial.X * d₀).natDegree ≤ Δ)
    (deg_Ψ : ∀ i, (Ψ i).totalDegree ≤ Δ)
    -- `d₀(x) y_i(x) = Ψ_i(x, y(x^q))`
    (eqy : ∀ i, algebraMap (Polynomial E) (PowerSeries E) d₀ * y i =
      aeval (fun k : Option (Fin t) => k.elim PowerSeries.X
        (fun l => PowerSeries.expand q (by omega) (y l))) (Ψ i))
    -- `Y_i ↦ Φ_{x,i} = Ψ_i/d₀` is a finite endomorphism of `C(x)[Y_1, …, Y_t]`
    (finite : (aeval (R := RatFunc E) (fun i : Fin t =>
      (C ((algebraMap (Polynomial E) (RatFunc E) d₀)⁻¹) *
        aeval (fun k : Option (Fin t) => k.elim (C RatFunc.X) X) (Ψ i) :
          MvPolynomial (Fin t) (RatFunc E)))).toRingHom.Finite)
    (P : MvPolynomial (Option (Fin t)) E) (hP : P ≠ 0) (deg_P : P.totalDegree ≤ D) :
    let n := t + 1
    let c := 8 * n ^ 2
    let L := q * Δ ^ n
    let K := 2 * n.factorial * c ^ (n * (n + 1))
    let C₀ := D * L ^ 2 * K ^ 2
    let B : ℕ → ℕ := fun r => C₀ ^ (r ^ 2)
    -- `ord_x P(x, y(x)) ≤ D (n B_n)^{2n²}`
    (aeval (fun k : Option (Fin t) => k.elim PowerSeries.X y) P).order ≤
      ((D * (n * B n) ^ (2 * n ^ 2) : ℕ) : ℕ∞) :=
  CandidateII.Principal.theorem_A_1 hq char ht hD hΔ y indep d₀ Ψ hd₀ deg_d₀ deg_x_d₀ deg_Ψ eqy finite P hP deg_P

/-- **Theorem A.1, the logarithmic bound uniform in the dimension**, with an absolute constant `K₀`:
`log(2 + ord_x P(x,y(x))) ≤ K₀ n⁴ (log D + log q + n log Δ + n² log(2n))`, `n = t + 1`.
The order is finite by `multiplicity_estimate`, so `order.toNat` is the order.

Uses: OpenAI library.
Difference: as in `multiplicity_estimate`. The two remarks that follow the bound in the statement (polynomial in
`D, q, Δ` for fixed dimension; `O(N^7)` for `t = O(N)`, `log D = O(N)`, `log Δ = O(N²)`) are
`Local.polynomial_bound` and `Local.log_bound_seventh`. -/
theorem multiplicity_estimate_logarithmic.{u} :
    ∃ K₀ : ℝ, ∀ (E : Type u) [Field E] [IsAlgClosed E] (q t D Δ : ℕ)
      (hq : 2 ≤ q) (_ : (q : E) ≠ 0) (_ : 1 ≤ t) (_ : 2 ≤ D) (_ : 2 ≤ Δ)
      (y : Fin t → PowerSeries E)
      (_ : AlgebraicIndependent E (fun i : Option (Fin t) => i.elim PowerSeries.X y))
      (d₀ : Polynomial E) (Ψ : Fin t → MvPolynomial (Option (Fin t)) E)
      (_ : d₀.coeff 0 ≠ 0) (_ : d₀.natDegree ≤ Δ) (_ : (Polynomial.X * d₀).natDegree ≤ Δ)
      (_ : ∀ i, (Ψ i).totalDegree ≤ Δ)
      (_ : ∀ i, algebraMap (Polynomial E) (PowerSeries E) d₀ * y i =
        aeval (fun k : Option (Fin t) => k.elim PowerSeries.X
          (fun l => PowerSeries.expand q (by omega) (y l))) (Ψ i))
      (_ : (aeval (R := RatFunc E) (fun i : Fin t =>
        (C ((algebraMap (Polynomial E) (RatFunc E) d₀)⁻¹) *
          aeval (fun k : Option (Fin t) => k.elim (C RatFunc.X) X) (Ψ i) :
            MvPolynomial (Fin t) (RatFunc E)))).toRingHom.Finite)
      (P : MvPolynomial (Option (Fin t)) E) (_ : P ≠ 0) (_ : P.totalDegree ≤ D),
      let n : ℝ := ((t + 1 : ℕ) : ℝ)
      Real.log (2 + ((aeval (fun k : Option (Fin t) => k.elim PowerSeries.X y) P).order.toNat : ℝ)) ≤
        K₀ * n ^ 4 * (Real.log D + Real.log q + n * Real.log Δ + n ^ 2 * Real.log (2 * n)) :=
  CandidateII.Principal.theorem_A_1_logarithmic

end Multiplicity

end MahlerEquations.ArticleII

/-! ## The test on zeros of page 2 -/

namespace MahlerEquations.ArticleII
open Metric

/-- **Two substitutions and a test on zeros** (page 2, label `main:zerotest`). `q ≥ 2`, `ℓ` is a prime that does not divide `q`,
`A` and `B` have coefficients in `ℤ_(ℓ)` (`good`), `Ā = 1 - z` and `B̄(1) ≠ 0` (`red` is the reduction modulo `ℓ`), and `F` is the
solution of `F(z) = z/(1-z) + A(z) F(z^q) + B(z) F(z^{qℓ})`, `F(0) = 0`. Then (i) and (ii) are equivalent.

(i) For every algebraic `α` with `0 < |α| < 1` the values `(θ^j F)(α^n)`, `j ≥ 0`, `n ≥ 1`, `(n,q) = 1`, are algebraically independent
over the algebraic numbers. Each point is considered separately.

(ii) There is no pair `(β,k)`, `k ≥ 0`, with `0 < |β| < 1` and `A(β) = B(β^{ℓ^k}) = 0`.

Uses: OpenAI library. Difference: none in the assertion. `F` is taken as a holomorphic function on the open unit disc; it exists and is
unique there (`zero_test_solution`, `zero_test_solution_unique` in `Results.lean`). `zero_test_finite` bounds `k`. -/
theorem zero_test {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q) (hqℓ : ¬ ℓ ∣ q) {A B : Polynomial ℚ}
    (hA : good ℓ A) (hB : good ℓ B) (redA : red (ZMod ℓ) A = 1 - Polynomial.X)
    (redB : (red (ZMod ℓ) B).eval 1 ≠ 0) {F : ℂ → ℂ}
    (holomorphic : DifferentiableOn ℂ F (ball 0 1)) (zero : F 0 = 0)
    (equation : ∀ z : ℂ, ‖z‖ < 1 →
      F z = z / (1 - z) + Polynomial.aeval z A * F (z ^ q) + Polynomial.aeval z B * F (z ^ (q * ℓ))) :
    (∀ α : ℂ, IsAlgebraic ℚ α → 0 < ‖α‖ → ‖α‖ < 1 →
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun u : ℕ × {n : ℕ // 0 < n ∧ Nat.Coprime n q} =>
        (fun (G : ℂ → ℂ) (z : ℂ) => z * deriv G z)^[u.1] F (α ^ u.2.val))) ↔
    ¬ ∃ (β : ℂ) (k : ℕ), 0 < ‖β‖ ∧ ‖β‖ < 1 ∧ Polynomial.aeval β A = 0 ∧
      Polynomial.aeval (β ^ (ℓ ^ k)) B = 0 :=
  CandidateII.Zeros.zero_test hq hqℓ hA hB redA redB ⟨holomorphic, zero, equation⟩

end MahlerEquations.ArticleII

/-! ## The holomorphic solution of (1.2)

The Main Theorem above takes the solution of (1.2) as a power series in `z` and in the increments of the parameters. Here the solution
is the holomorphic function of the article. -/

namespace MahlerEquations.ArticleII
open Metric CandidateII.Bridge

section Holomorphic
variable {q ℓ : ℕ} [Fact ℓ.Prime] {I : Type} {G : I → Type}

omit [Fact ℓ.Prime] in
/-- **The holomorphic solution of (1.2)** (Section 1.1, label `ext:system`) for the index `c`, the input `g = p/(1-z^a)^b` and the parameters
in the polydisc of radius `ρ` around `(v₀, w₀)`: what `HolomorphicSolution` says. `AnalyticOnNhd ℂ` on an open set of `ℂ³` means
holomorphic in the three variables together. -/
theorem holomorphic_solution_iff (t : Data ℓ q I G) (c : I) (g : G c) (v₀ w₀ : ℂ) (ρ : ℝ) (Φ : ℂ → ℂ → ℂ → ℂ) :
    HolomorphicSolution t c g v₀ w₀ ρ Φ ↔ 0 < ρ ∧
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × ℂ => Φ p.1.1 p.1.2 p.2) ((ball 0 1 ×ˢ ball v₀ ρ) ×ˢ ball w₀ ρ) ∧
      (∀ v ∈ ball v₀ ρ, ∀ w ∈ ball w₀ ρ, Φ 0 v w = 0) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ v ∈ ball v₀ ρ, ∀ w ∈ ball w₀ ρ,
        Φ z v w = Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g +
          (Polynomial.aeval z (t.A c) + w * Polynomial.aeval z (t.D c)) * Φ (z ^ q) v w +
          v * Polynomial.aeval z (t.B c) * Φ (z ^ (q * ℓ)) v w +
          ℓ * ∑ d ∈ t.more c, Polynomial.aeval z (t.P c d) * Φ (z ^ (q * d)) v w :=
  ⟨fun h => ⟨h.pos, h.holomorphic, h.zero, h.equation⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- **Only holomorphy in `z` is assumed.** `Φ` is the holomorphic solution as soon as, for each `(v, w)` in the polydisc, `Φ(·, v, w)` is
holomorphic in `|z| < 1`, vanishes at `0` and satisfies (1.2). For fixed `(v, w)` there is exactly one such function on the disc
(`solution_unique_at_fixed_parameters`, `holomorphic_solution_exists`). Holomorphy in the three variables together follows. -/
theorem holomorphic_solution_iff_at_fixed_parameters (hq : 2 ≤ q) (t : Data ℓ q I G) (c : I) (g : G c) (v₀ w₀ : ℂ) (ρ : ℝ) (Φ : ℂ → ℂ → ℂ → ℂ) :
    HolomorphicSolution t c g v₀ w₀ ρ Φ ↔ 0 < ρ ∧ ∀ v ∈ ball v₀ ρ, ∀ w ∈ ball w₀ ρ,
      DifferentiableOn ℂ (fun z => Φ z v w) (ball 0 1) ∧ Φ 0 v w = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        Φ z v w = Polynomial.aeval z (t.p c g) / (1 - z ^ t.a c g) ^ t.b c g +
          (Polynomial.aeval z (t.A c) + w * Polynomial.aeval z (t.D c)) * Φ (z ^ q) v w +
          v * Polynomial.aeval z (t.B c) * Φ (z ^ (q * ℓ)) v w +
          ℓ * ∑ d ∈ t.more c, Polynomial.aeval z (t.P c d) * Φ (z ^ (q * d)) v w :=
  ⟨fun h => ⟨h.pos, fun _ hv _ hw => let s := h.at_parameters hv hw; ⟨s.holomorphic, s.zero, s.equation⟩⟩,
    fun h => .of_pointwise t hq h.1 fun v hv w hw => let s := h.2 v hv w hw; ⟨s.1, s.2.1, s.2.2⟩⟩

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ] [∀ c, Nonempty (G c)]

/-- **Main Theorem, independence, for the holomorphic solutions** (label `ext:class`, first assertion). As `independence_with_pivot`, but
`Φ b g` is the solution of (1.2), holomorphic in `z` and the parameters around the node `(v, w)` of `b`. The observation
is written out: `F^{[r,s]}(z) = (r! s!)⁻¹ ∂_v^r ∂_w^s Φ(z, v, w)` at the node, then `j` times `θ = z d/dz`, then the value at `α^n`.

Uses: OpenAI library (through Theorem A.1).
Difference: `K` is any algebraic closure of `ℚ` with a map to `ℂ`; the paper has `K ⊂ ℂ`. The solution exists and is unique:
`holomorphic_solution_exists`, `solution_unique_at_fixed_parameters`. -/
theorem independence_for_holomorphic_solutions (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K)) (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    -- the solutions
    (ρ : ∀ b : Block N, G b.1 → ℝ) (Φ : ∀ b : Block N, G b.1 → ℂ → ℂ → ℂ → ℂ)
    (solution : ∀ b g, HolomorphicSolution t b.1 g (algebraMap K ℂ b.2.val.1) (algebraMap K ℂ b.2.val.2) (ρ b g) (Φ b g))
    -- the point
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1)
    -- the pivot condition (1.3) for each index and chosen node
    (piv : ∀ b : Block N, ∀ i : ℕ, ∃ d, vertex t b.1 b.2.val d ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n q →
      (weight t b.1 b.2.val d).eval (α ^ (q ^ i * n)) ≠ 0) :
    AlgebraicIndependent K (fun z : Index q G N =>
      let b := z.val.1
      let (g, n, k, r, s) := z.val.2
      (fun (f : ℂ → ℂ) (z : ℂ) => z * deriv f z)^[k]
        (fun z => ((r.factorial : ℂ) * s.factorial)⁻¹ *
          iteratedDeriv r (fun v => iteratedDeriv s (fun w => Φ b g z v w) (algebraMap K ℂ b.2.val.2)) (algebraMap K ℂ b.2.val.1))
        (algebraMap K ℂ α ^ n)) :=
  main_holomorphic (C := AlgebraicClosure (ZMod ℓ)) t N j α hq hqℓ residual hα0 hα1 permitted ρ Φ solution
    (fun b i => by simpa only [Nat.zero_add] using piv b i)

open Matrix MvPolynomial in
/-- **Main Theorem, rank at every point, for the holomorphic solutions** (label `ext:class`, second assertion). As
`rank_and_ideal_without_pivot`, but the solutions `Φ b g` are the holomorphic ones. `val H x` is the number that the tuple `x = (b, g, n, j, r, s)`
prescribes at `α^{q^H}`: `F^{[r,s]}(z) = (r! s!)⁻¹ ∂_v^r ∂_w^s Φ(z, v, w)` at the node, then `j` times `θ = z d/dz`, then the value at
`α^{q^H n}`. In `hval`, which only defines `val`, the order `j` is the variable `k`. The list is `u_k = val (i k) (z k)`.

Uses: OpenAI library (through Theorem A.1).
Difference: `K` as in the first assertion. -/
theorem rank_for_holomorphic_solutions (hq : 2 ≤ q) (hqℓ : Nat.Coprime q ℓ)
    (t : Data ℓ q I G) (residual : tests (AlgebraicClosure (ZMod ℓ)) t)
    (j : K →+* PadicAlgCl ℓ) (N : I → Set (K × K)) (permitted : ∀ c, ∀ x ∈ N c, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    -- the solutions
    (ρ : ∀ b : Block N, G b.1 → ℝ) (Φ : ∀ b : Block N, G b.1 → ℂ → ℂ → ℂ → ℂ)
    (solution : ∀ b g, HolomorphicSolution t b.1 g (algebraMap K ℂ b.2.val.1) (algebraMap K ℂ b.2.val.2) (ρ b g) (Φ b g))
    -- the point
    (α : K) (hα0 : 0 < ‖algebraMap K ℂ α‖) (hα1 : ‖algebraMap K ℂ α‖ < 1)
    -- the observations
    (val : ℕ → Index q G N → ℂ)
    (hval : ∀ H x, val H x =
      let b := x.val.1
      let (g, n, k, r, s) := x.val.2
      (fun (f : ℂ → ℂ) (z : ℂ) => z * deriv f z)^[k]
        (fun z => ((r.factorial : ℂ) * s.factorial)⁻¹ *
          iteratedDeriv r (fun v => iteratedDeriv s (fun w => Φ b g z v w) (algebraMap K ℂ b.2.val.2)) (algebraMap K ℂ b.2.val.1))
        (algebraMap K ℂ α ^ (q ^ H * n)))
    -- the finite list `u`
    (m : ℕ) (z : Fin m → Index q G N) (i : Fin m → ℕ) :
    (∃ H, ∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) ∧
    ∀ H, (∀ k, i k ≤ H ∧ pivot t N α H (z k).val.1) →
      -- `ξ` is the list of the `d` observations `e a` at `α^{q^H}`; `b` and `M` have entries in `K`
      ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
        -- `ξ` involves only indices and nodes that occur in `u`
        (∀ a, ∃ k, (e a).val.1 = (z k).val.1) ∧
        -- `b` and `M` come from applying the equations and their derivatives `H - i_k` times to `u_k`
        (∀ k, let R := II105.advance (row t N α) (i k) (z k) (H - i k)
          b k = R.1 ∧ (∀ a, M k a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
        -- `u = b + M ξ`
        (∀ k, val (i k) (z k) = algebraMap K ℂ (b k) + ∑ a, algebraMap K ℂ (M k a) * val H (e a)) ∧
        -- the transcendence degree
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun k => val (i k) (z k))) = M.rank ∧
        -- the ideal of relations
        RingHom.ker (aeval (R := K) fun k => val (i k) (z k)) =
          Ideal.span {p | ∃ lam : Fin m → K, M.transpose *ᵥ lam = 0 ∧ p = ∑ k, C (lam k) * (X k - C (b k))} :=
  main_holomorphic_rank (k := AlgebraicClosure (ZMod ℓ)) t N j α hq hqℓ residual hα0 hα1 permitted ρ Φ solution val hval m z i

end Holomorphic
end MahlerEquations.ArticleII

/-! ## The same theorems under the numbers of the article -/

namespace MahlerEquations.ArticleII

@[inherit_doc opening_series_algebraicIndependent] alias abstract_statement := opening_series_algebraicIndependent
@[inherit_doc universal_example_algebraicIndependent] alias corollary_1_1 := universal_example_algebraicIndependent
@[inherit_doc weighted_example_algebraicIndependent] alias corollary_1_2 := weighted_example_algebraicIndependent
@[inherit_doc solves_iff] alias equation_1_2 := solves_iff
@[inherit_doc residual_hypotheses_iff] alias hypotheses_1_2 := residual_hypotheses_iff
@[inherit_doc pivot_iff] alias pivot_1_3 := pivot_iff
@[inherit_doc vertex_iff] alias vertex_def := vertex_iff
@[inherit_doc value_iff] alias value_def := value_iff
@[inherit_doc value_at_place_iff] alias value_def_place := value_at_place_iff
@[inherit_doc independence_with_pivot] alias main_theorem_independence := independence_with_pivot
@[inherit_doc rank_and_ideal_without_pivot] alias main_theorem_rank := rank_and_ideal_without_pivot
@[inherit_doc main_theorem_at_finite_place] alias remark_4_5_finite := main_theorem_at_finite_place
@[inherit_doc divisor_class_nonvanishing] alias proposition_2_4 := divisor_class_nonvanishing
@[inherit_doc regular_value_iff] alias reg_def := regular_value_iff
@[inherit_doc lifting_of_relations] alias corollary_5_1 := lifting_of_relations
@[inherit_doc lifting_of_relations_at_finite_place] alias corollary_5_1_finite := lifting_of_relations_at_finite_place
@[inherit_doc functions_algebraicIndependent] alias corollary_5_2 := functions_algebraicIndependent
@[inherit_doc hypertranscendental] alias corollary_5_2_hypertranscendental := hypertranscendental
@[inherit_doc constant_weight_equation] alias equation_of_W := constant_weight_equation
@[inherit_doc mixed_weights] alias theorem_5_6_infinite := mixed_weights
@[inherit_doc mixed_weights_at_finite_place] alias theorem_5_6_finite := mixed_weights_at_finite_place
@[inherit_doc mixed_example_algebraicIndependent] alias example_1_6 := mixed_example_algebraicIndependent
@[inherit_doc mixed_example_ranks] alias example_1_6_ranks := mixed_example_ranks
@[inherit_doc multiplicity_estimate] alias theorem_A_1 := multiplicity_estimate
@[inherit_doc multiplicity_estimate_logarithmic] alias theorem_A_1_logarithmic := multiplicity_estimate_logarithmic

end MahlerEquations.ArticleII
