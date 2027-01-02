# Glossary: the objects of the articles in Lean

Taken from the headers of `MahlerEquations/ArticleI/Main.lean` and `MahlerEquations/ArticleII/Main.lean`.

## Article I: how to read the statements

`α`, `β` are elements of `K`, `B` is a list of symbols, `t` is the size of the finite type `I`.
* `aeval y P` is `P(y)`; `RingHom.ker (aeval y)` is the ideal of all relations over `K` among the
  `y_i`.
* `IntermediateField.adjoin K (Set.range y)` is `K(y_1, …, y_t)`, and `Algebra.trdeg K` its
  transcendence degree over `K`.
* `let _ := φ.toAlgebra` makes the target of `φ` a `K`-algebra through `φ`; after it, the two items
  above are read in that target.
* `Submodule.span K (Set.range v)` is the span of `v_1, …, v_t`, `Module.finrank` its dimension.
* `∀ᶠ T in Filter.atTop, P T`: `P T` holds for every sufficiently large `T`.
* `s.factorization p` is `ν_p(s)`. `Real.posLog` is `log⁺`. `(n : Cardinal)` is the number `n`.
* `(∑ i, C (c i) * X i) - C k` is the affine form `∑ c_i Y_i - k`.
* `Transcendental K x`, `AlgebraicIndependent K x`: `x` is transcendental over `K`; the family `x`
  is algebraically independent over `K`.
* `∑' n, u n` is the sum of the series, and `0` by convention if it does not converge. `Summable u`
  says that it converges for every order of the terms; in `ℂ` this is absolute convergence. `HasSum
  u s` says that it converges in this sense and that its sum is `s`.
* `eval₂Hom f y R` is `R(y)`, with the coefficients of `R` sent by the ring map `f`.
  `MvPolynomial.map f R` is `R` with each coefficient replaced by its image under `f`.
* `R.support.sup fun m => (R.coeff m).natAbs` is `‖R‖_∞`, the largest absolute value of a
  coefficient.
* `W.mkQ x` is the class of `x` in the quotient by the subspace `W`; `⨆ i, W i` is the sum of the
  subspaces `W i`.
* `S →₀ ℕ` is the set of exponent vectors `a ∈ ℕ^S`. `MvPowerSeries.coeff a B` is `[X^a] B`, and
  `PowerSeries.coeff n f` is `[z^n] f`. `PowerSeries.order` is `ord_0`, with value `∞` at `0`.
* `Option I` is `I` with one more element, `none`; `o.elim x g` is `x` for `o = none` and `g i` for
  `o = some i`.
* `IsConjRoot ℚ x z`: `z` is a conjugate of `x` over `ℚ`. `𝓞 E`: the ring of integers of `E`.

## Article I: definitions

Paths are relative to `development/`. The number after a file is the line of the definition.

Series and equations.
* `K`: the algebraic closure of `ℚ` in `ℂ`; `embed` is its inclusion in `ℂ`
  (`article-one-base/Exact/Targets.lean` 9).
* `Series`: `K[[z]]` (`article-one-base/Exact/Targets.lean` 10).
* `Alphabet`: a finite set `S` of natural numbers; `PrimeSet S`: its elements are primes
  (`article-one-base/Exact/Targets.lean` 30).
* `index S a`: the dilation `s(a) = ∏ p^{a_p}` (`article-one-base/Exact/Targets.lean` 32).
* `V d f`: `f(z^d)` (`article-one-base/Exact/Targets.lean` 34).
* `applyOp S P f`: `P((V_p)_{p ∈ S}) f` (`article-one-base/Exact/Targets.lean` 37).
* `AllowedRHS R`: `R` is a rational function, `R(0) = 0`, and its finite poles are roots of unity
  (`article-one-base/Exact/Targets.lean` 27).
* `cl f`: the class `[f]`, in `K[[z]]` modulo the power series that are rational functions
  (`article-one-base/Exact/Targets.lean` 59).
* `RegularValue f α k`: `f` is a rational function without pole at `0` or `α`, and `f(α) = k`
  (`article-one-base/Exact/Targets.lean` 66).
* `R1.functionalDegree f`: the transcendence degree of `K(z)(f_1, …, f_t)` over `K(z)`
  (`article-one-base/FunctionalRankR1.lean` 71).
* `widen h P`: `P` as a polynomial in the variables of a larger set of primes
  (`article-one-base/Exact/Operators.lean` 46).
* `Width.diffSpan P`: `L(P)`, the `ℚ`-span of the differences `a - b` of exponents of `P`
  (`extensions/CandidateI/Width.lean` 209).

Places and values.
* `Place E`: an infinite or finite place of the number field `E`
  (`article-one/ArticleOne/I4DescensoChart.lean` 8).
* `evaluationField v`: `ℂ`, or the completion of the algebraic closure of `E_v`. At a finite place
  the absolute value is Mathlib's, the one of the paper to a fixed power, at least 1. So `|α|_v < 1`
  means the same for both, and a lower bound below implies the one of the paper with the same
  constants (`finite_place_normalization`)
  (`article-one/ArticleOne/I4DescensoAllPlaces.lean` 12).
* `Absolute φ (φ α) f y`: `∑ φ([z^n] f) φ(α)^n` converges absolutely and its sum is `y`; that is,
  `y = f(α)` in the embedding `φ` (`article-one/ArticleOne/I4ContactoEval.lean` 9).
* `PlaceRealization F`: for each place `v` of `F` an isometric embedding `inclusion v` of the
  completion `F_v` in `evaluationField v` (`article-one/ArticleOne/I4DescensoAllPlaces.lean` 51).
* `completionEmbedding v`: `F → F_v`; at an infinite place the target is `ℂ`
  (`article-one/ArticleOne/I4DescensoCompletion.lean` 16).
* `haff R`: `h_aff(R)`, the absolute logarithmic height of the coefficients of `R` and `1`
  (`extensions/CandidateI/Thin/FinalStatement.lean` 136).
* `I4Dispersa.Printed.coefficientHouse A`: the largest modulus of a coefficient of `A` under any
  embedding of the field in `ℂ` (`article-one/ArticleOne/I4DispersaHouseMeasure.lean` 38).

Symbols (Section 2).
* `RowRing S`: `K[[X_p : p ∈ S]]` (`article-one-base/Exact/Rows.lean` 9).
* `RegularOperator S B`: `B = N/D` with polynomials `N`, `D` and `D(0) = 1`, that is, `B ∈ 𝓡`
  (`article-one-base/BandStatements.lean` 10).
* `Labels`: a finite set of seeds: `none` is `ι`, and `some h` is `Θ_{k,χ}` with `k = h.weight`
  and `χ = h.χ`, primitive of conductor `h.level` (`article-one-base/Exact/NormalForm.lean` 9).
* `action hS B`: `F_B` for a symbol `B = (B_Θ)`, `Θ ∈ L` (`article-one/ArticleOne/I4BaseOperators.lean` 9). The
  definition is indirect; `PrincipalFamily.action_coefficients` proves the printed formula:
  `[z^n] F_B = ∑_{Θ, a} [X^a]B_Θ · [z^n] Θ(z^{s(a)})`, a finite sum for each `n`.
* `expression S L A`: `F_A` for a vector `A` of polynomials, a finite sum of rational functions
  (`article-one-base/Exact/NormalForm.lean` 11).
* `Operators.polynomialRows S`: the polynomials, as a subspace of `K[[X]]`
  (`article-one/ArticleOne/I4BaseOperators.lean` 53).
* `Operators.symbolClass B`: the class `[B]` in `𝓠_S` (`article-one/ArticleOne/I4BaseOperators.lean` 71).
* `Operators.classRank B`: `dim_K ⟨[B_1], …, [B_t]⟩` in `𝓠_S`
  (`article-one/ArticleOne/I4BaseOperators.lean` 111).
* `idealForms B α`: the affine forms `∑ c_i Z_i - F_C(α)` with `C = ∑ c_i B_i` a vector of
  polynomials (`extensions/CandidateI/Thin/FinalStatement.lean` 109).
* `listSupport B`: the supported dilations: `s(a)` with `[X^a] B_{i,Θ} ≠ 0` for some `i`, `Θ`
  (`extensions/CandidateI/Thin/FinalStatement.lean` 57).
* `limitingSupport B`: `Λ`, the limit points of `x(s) = (ν_p(s) log p / log s)_p` as `s → ∞` in
  the support (`limitingSupport_eq`) (`extensions/CandidateI/Thin/FinalStatement.lean` 49).
* `trace B p`: `Λ_p = Λ ∩ {x_p = 0}`, and `Λ` if `p ∉ S`
  (`extensions/CandidateI/Thin/FinalStatement.lean` 53).
* `sumsAtMost N d`: the sums of at most `d` elements of `N`, with repetitions
  (`article-one/ArticleOne/I4ContactoDense.lean` 11).
* `Functional.formalMap`: `K[[z]] → E((z))` (`article-one/ArticleOne/I4BaseCoeffExtension.lean` 200).
* `CoeffExtension.rationalLaurent`: `E(z) → E((z))` (`article-one/ArticleOne/I4BaseCoeffExtension.lean` 137).
* `Functional.constMap`: `K → E(z)`, the constants (`article-one/ArticleOne/I4BaseCoeffExtension.lean` 189).

Band condition (Section 10), `extensions/CandidateI/AnyBasis/Descent.lean`.
* `AnyBasis.Bases`: an integral basis of the functions on the units modulo each conductor, as in the article (61). One exists for every
  conductor: `nonempty_integralBasis` (54).
* `AnyBasis.Data bases S I`: for each `i` a type and rational weights `c_i(s)`; the primes of the conductors are in `S` (82).
* `Data.series A i`: `F_i(z) = ∑_{s ∈ M_S} c_i(s) Θ_i(z^s)` (90).
* `Data.Bounded A p`: for `s ≤ X` the weights and a common denominator are at most `(X + 2)^p` (98).
* `Data.Spans A T U`: for each type, the rows `(c_i(s))_i` with `s ∈ M_S`, `T ≤ log s ≤ U`, span the whole space (104).

Infinite sets of primes (Corollary 1.3), `extensions/CandidateI/InfinitePrimes/`.
* `Large P`: `P` is a set of primes, `∑_{p ∈ P} 1/p = ∞`, and its upper density relative to the primes is one
  (`extensions/CandidateI/InfinitePrimes/Reserve.lean` 15).
* `Index P`: the nonempty sets `S` of primes, finite or infinite, with `S \ P` finite
  (`extensions/CandidateI/InfinitePrimes/Selection.lean` 21).
* `count b S n`: the coefficient of `z^n` in `G_S` (`b = false`) or in `T_S` (`b = true`)
  (`extensions/CandidateI/InfinitePrimes/Counts.lean` 14).
* `value z b S`: the sum of `count b S n · z^n`, that is, `G_S(z)` or `T_S(z)`
  (`extensions/CandidateI/InfinitePrimes/Counts.lean` 127).
* `Separate P φ z b`, `Joint P φ z`: the values of one family, or of the two together, are algebraically independent over `K`
  (`extensions/CandidateI/InfinitePrimes/Places.lean` 55).
* `Smooth S d`: `d ∈ M_S`, that is, `d ≥ 1` and all its prime divisors are in `S`
  (`extensions/CandidateI/InfinitePrimes/Lambert.lean` 10).
* `PisotSalem α e`: the condition (PS) of the article at `α` for the exponent `e`
  (`extensions/CandidateI/Printed/Mark.lean` 28).

Valuation weights (Section 1).
* `I6B.Bases S`: the elements of `S` are pairwise coprime integers `≥ 2` (`article-one/ArticleOne/BWeights.lean`
  8).
* `I6B.Weight S M b D`: a weight (W): polynomials `A_{r,τ}` of degree at most `D`, `M, b ≥ 1`
  (`article-one/ArticleOne/BWeights.lean` 12).
* `a.seq n`: `a(n) = A_{n mod M, ν(n) mod b}(ν(n))` for `n ≥ 1`, and `0` for `n = 0`;
  `ν_g(n)` is the largest `j` with `g^j ∣ n`
  (`article-one/ArticleOne/BWeights.lean` 20).
* `I6B.Periodic u`: `u(n)`, `n ≥ 1`, is periodic; `I6B.periods` is the space of these sequences
  (`article-one/ArticleOne/BWeights.lean` 69).
* `I6B.complexDegree f`: the transcendence degree of `ℂ(z)(f_1, …, f_t)` over `ℂ(z)`
  (`article-one/ArticleOne/BRank.lean` 47).

## Article II: how to read the statements

`q`, `ℓ`, `n`, `j`, `r`, `s`, `α` are those of the article. `AlgebraicIndependent K x` is algebraic
independence over `K` of a family `x`; a family indexed by a product of types runs over all its indices.
`iteratedDeriv j U` is the `j`-th derivative, `ball 0 1` the open unit disc of `ℂ`,
`DifferentiableOn ℂ U (ball 0 1)` says that `U` is holomorphic there. `algebraMap K ℂ` is the inclusion
of `K` in `ℂ`. `Algebra.trdeg K L` is the transcendence degree, `IntermediateField.adjoin K S` the field
`K(S)`, `RingHom.ker (aeval u)` the ideal `I_K(u)` of the polynomials that vanish at `u`.
`PadicAlgCl ℓ` is `ℚ̄_ℓ` with its norm, `AlgebraicClosure (ZMod ℓ)` is `𝔽̄_ℓ`. An index `z` of an
observation is a tuple `(b, g, n, j, r, s)`; `z.val.1` is `b`.

## Article II: definitions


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

## Names inside `development/`

The names come from the history of the work and say nothing about the state of a file: everything in this project is compiled and audited alike. The public names of `MahlerEquations/` are the stable ones.

| Name | Meaning |
|---|---|
| `CandidateI.*`, `CandidateII.*` | the theorems written last, closest to the printed statements. `Candidate` is the name of the layer |
| `StableI.*`, `StableII.*` | a few theorems that assemble an earlier version |
| `ArticleI.*`, `ArticleIFrozen`, files of `development/article-one-base` | the oldest layer of Article I |
| `I4Base`, `I4Contacto`, `I4Descenso`, `I4Dispersa`, `I6B`, `Port103`, … (Article I); `II106`, `II241`, `A192`, … (Article II) | namespaces named after the step of the work that produced them; `A…` is Appendix A |

| Section of Article I | Where most of its theorems are |
|---|---|
| 1, 2 | `CandidateI.Direct`, `CandidateI.Opening`, `CandidateI.A1`, `CandidateI.Lifts`, `I4Base`, `I6bA2` |
| 3 to 5 | `ArticleI.*`, `I4Contacto`, `CandidateI.Printed` |
| 6 to 8 | `CandidateI.Printed`, `StableI.Face`, `CandidateI.Width`, `CandidateI.TwoForms`, `CandidateI.Forms` |
| 9 | `CandidateI.Direct`, `CandidateI.Thin`, `CandidateI.Trace`, `CandidateI.Scales`, `CandidateI.Timing` |
| 10 to 13 | `CandidateI.Direct`, `CandidateI.AnyBasis`, `I4Descenso` |
| 14 | `I4Dispersa`, `Port103`, `CandidateI.Sections` |
| 15 | `I6B`, `CandidateI.ValuePlace` |
| 16, 17 | `CandidateI.GridConvex`, `CandidateI.Orbits`, `CandidateI.Weights`, `CandidateI.Values`, `CandidateI.Sections` |

| Section of Article II | Where most of its theorems are |
|---|---|
| 1 | `II106`, `CandidateII.Bridge`, `CandidateII.Opening`, `CandidateII.Zeros` |
| 2 | `II174`, `II175`, `CandidateII.Local` |
| 3 | `II118` to `II169`, `CandidateII.Local` |
| 4 | `II105` to `II108`, `II180`, `II193`, `II204` |
| 5 | `CandidateII.Mixed`, `CandidateII.Joint`, `II258`, `II261` |
| 6 | `CandidateII.Zeros`, `II222`, `II226`, `II230` |
| Appendix A | `A160` to `A192`, `StableII` |
