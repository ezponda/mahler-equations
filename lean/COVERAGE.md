# What is formalized

A printed statement counts as **proved** only if each of its parts is. AI systems (Codex and Claude) compared the formal statements with the printed ones by reading. Lean does not check this comparison, and no person has checked it.

**The published inputs of Article I.** A theorem that has input (a) or (b) as an argument (`README.md`) counts as proved here, because the article takes the same two results from the literature. The column "Uses" shows it. The rows of the table whose claim is an input itself have the status `PUBLISHED_INPUT` and are not counted as proved.

## Article I

Numbered statements and their parts: **218 of 221** proved, 2 in part, 1 not provable (conjectures, definitions). These numbers count the rows of `coverage/I.tsv`, where a statement with several parts has several rows. 14 of them belong to numbered remarks and examples, and some others to a remark or an example printed after a statement. Of the 218, 154 use neither input.

| Rows of the table | as printed | stronger than printed | equivalent, with the equivalence proved | in part | under an extra hypothesis | not formalized | published input | not provable statements | all |
|---|---|---|---|---|---|---|---|---|---|
| numbered statements and their parts | 130 | 84 | 4 | 2 |  |  |  | 1 | 221 |
| assertions of the text | 77 | 22 | 1 | 26 | 1 | 3 | 4 | 9 | 143 |
| steps of proofs | 20 | 3 |  | 2 |  |  |  |  | 25 |

| Statement | Title | Status | Uses |
|---|---|---|---|
| Conjecture C | Rank preservation | open conjecture, not proved; what its environment says about it is | none |
| Theorem A | Rank preservation at algebraic points | proved | (a) and (b) |
| Theorem 9.2 | Finite trace of the limiting support | proved | (a) |
| Theorem B | Rank for valuation weights | proved | none |
| Corollary 1.1 | Weighted valuations | proved | none |
| Corollary 1.2 | Lambert sums with restricted prime factors | proved | none |
| Corollary 1.3 | Infinite prime sets | proved | (a) and (b) |
| Theorem 2.1 | Rank of a list of rational operators | proved | (a) |
| Remark 2.2 | The case of a unique contracting place | proved | none |
| Corollary 2.3 | Scalar equations | proved | (a) and (b) |
| Lemma 2.4 | Affine elimination | proved | none |
| Corollary 2.5 | Lifting without an increase in degree | proved | (a) and (b) |
| Corollary 2.6 | Homogeneous lifting | proved | (a) and (b) |
| Corollary 2.7 | Rank of derivatives | proved | (a) and (b) |
| Theorem 2.8 | Two-prime face criterion | proved | (a) |
| Remark 2.9 | Coprime bases in condition (i) | proved | none |
| Lemma 3.1 | Uniqueness of the seed expansion | proved | none |
| Lemma 3.2 | Rationality criterion | proved | none |
| Lemma 3.3 | Minimal sums | proved | (a) |
| Lemma 4.1 | A Taylor gap at several places | proved | none |
| Theorem 5.1 | Order of contact | proved | none |
| Proposition 5.2 | The subspace fixed by rotations | proved | none |
| Lemma 5.3 | Detection near an extreme ray | proved | none |
| Lemma 5.4 | Reading a rational increment | proved | none |
| Lemma 5.5 | Increments at positive slope | proved | none |
| Lemma 5.6 | One elimination step | proved | none |
| Lemma 5.7 | Stabilization of unions of subspaces | proved | none |
| Lemma 5.8 | Independent rotations | proved | none |
| Lemma 5.9 | Simultaneous elimination | proved | none |
| Lemma 5.10 | Elimination after rotation | proved | none |
| Lemma 6.1 | Short multiples | proved | none |
| Lemma 6.2 | Specialization from separated shifts | proved | (a) |
| Theorem 6.3 | Strict cover criterion | proved | (a) |
| Remark 6.4 | Covers from partitions | proved | (a) |
| Lemma 7.1 | Separation by phases | proved | none |
| Lemma 7.2 | Uncovered area for disjoint triangles | proved | none |
| Lemma 7.3 | Angles at a common scale | proved | none |
| Lemma 7.4 | Minors for the additional rays | proved | none |
| Theorem 8.1 | Lower bounds at a prescribed place | proved | (a) |
| Remark 8.2 | Dependence on the subspace theorem | proved in part | none |
| Corollary 8.3 | A common denominator in two directions | proved | none |
| Lemma 8.4 | Width | proved | none |
| Proposition 8.5 | Exponent differences | proved | none |
| Proposition 8.6 | Equivalent forms | proved | none |
| Remark 8.7 | Four conditions | proved | none |
| Remark 8.8 | One equation in two bases | proved | none |
| Lemma 9.1 | Invariance of the limiting support | proved | none |
| Proposition 9.3 | Recognizing a finite trace | proved | none |
| Remark 9.4 | Scope of the finite-trace condition | proved | none |
| Corollary 9.5 | Several bases | proved | (a) |
| Lemma 9.6 | Families of regions | proved | none |
| Lemma 9.7 | No short relations | proved | (a) |
| Lemma 9.8 | Simultaneous phases | proved | none |
| Lemma 9.9 | Packets | proved | none |
| Lemma 9.10 | Compressed multiplication | proved | none |
| Lemma 9.11 | A linear Plünnecke inequality | proved | none |
| Proposition 9.12 | Rank after compression | proved | none |
| Lemma 9.13 | Specialization from packets | proved | none |
| Lemma 9.14 | Nested scales | proved | none |
| Remark 9.15 | Where the subspace theorem enters | proved in part | (a) |
| Theorem 10.1 | Degree descent under the band condition | proved | (a) |
| Lemma 10.2 | Rational operators | proved | none |
| Lemma 10.3 | Prefix estimate | proved | none |
| Lemma 11.1 | Tied valuations | proved | none |
| Lemma 11.2 | Coefficient window | proved | (a) |
| Lemma 12.1 | Nonvanishing of the leading term | proved | (a) |
| Lemma 13.1 | Lowering the degree of a relation | proved | (a) |
| Lemma 13.2 | Rotation of classes | proved | none |
| Corollary 13.3 | Bound at a point satisfying (PS) | proved | (a) |
| Theorem 13.4 | Descent for a single series | proved | (a) |
| Theorem 14.1 | Values for polynomial right-hand sides | proved | (b) |
| Lemma 14.2 | Moduli with small group exponent | proved | none |
| Lemma 14.3 | Contact for sections of a sparse series | proved | (b) |
| Corollary 14.4 | Polynomial right-hand sides at contracting places | proved | (b) |
| Corollary 15.1 | Pairwise coprime bases | proved | none |
| Lemma 15.2 | Periodicity test | proved | none |
| Lemma 15.3 | Uniform contact for valuation weights | proved | none |
| Corollary 15.4 | Valuation weights at a finite place | proved | none |
| Proposition 16.1 | Convex regions and omitted columns | proved | (a) and (b) |
| Corollary 16.2 | The first N powers | proved | (a) and (b) |
| Lemma 16.3 | Coprime groups of denominators | proved | none |
| Corollary 16.4 | Boundary of a rectangle of iterates | proved | (a) and (b) |
| Proposition 16.5 | Orbit criterion | proved | none |
| Remark 16.6 | One base | proved | none |
| Lemma 16.7 | Rotated differences | proved | none |
| Corollary 16.8 | Points moved by a local automorphism | proved | none |
| Corollary 16.9 | Joint transcendence at moved points | proved | none |
| Corollary 16.10 | Rotations and dilations | proved | none |
| Corollary 16.11 | Parameter derivatives | proved | (b) |
| Corollary 16.12 | Two seeds together | proved | none |
| Proposition 17.1 | Rank preservation and lifting | proved | none |
| Proposition 17.2 | Small weights and a new relation at a point | proved | none |
| Corollary 17.3 | A single orbit | proved | (a) |

**Section 9.** Lemmas 9.6, 9.9 and 9.10 and Proposition 9.12 are proved as printed, but the Lean proof of Theorem 9.2 does not pass through those four statements. It uses earlier forms of them: `CandidateI.Thin.Fam.phases_packets_fam` for Lemmas 9.8 and 9.9, and `CandidateI.Thin.Comp.thinrank_tails` for Lemma 9.10 and Proposition 9.12 in one step.

### Article I: what is missing

| Statement | Part | Status | What is missing |
|---|---|---|---|
| Remark 8.2 | whole | in part | That the thresholds of Lemmas 5.3 to 5.6 are explicit in the degrees of the given symbols, their resultants and the constant of the support estimate: in Lean they are existential. That the degree b_0 of the increments in Lemma 5.10 is explicit in the degrees of the symbols. That the symbols of the rotated copies and the factors E, D of their common denominator are computed from the given symbols. The sentences that no estimate for the stabilization of subspaces is needed, that the constants C_d of Theorem 5.1 enter, and that the general proof gives an ineffective threshold are about the proofs and have no formal statement. No algorithm is formalized. |
| Remark 9.15 | whole | in part | The dependence of the thresholds of Lemmas 9.8, 9.9 and 9.13 on the compactness argument and on Theorem 5.1; of the constant in (b) on the threshold of Lemma 9.7; of the constant in (c) on the thresholds chosen by compactness and on Theorem 5.1. The list in (2) of the results on which (b) and (c) rest, and the sentences that the proof gives no effective threshold for Lemma 9.7, that no effective constants are claimed, that Lemma 9.14 needs narrow anchors of mass close to one and that the route does not extend to a general strict cover, are about the proofs and have no formal statement. |

### Article I: what is not a statement to prove

The 10 rows with the status `NOT_APPLICABLE`, of every kind of row, by the column `nature`:

| conjecture | open question | remark on a method or on the literature | note on the formalization or on the use of AI |
|---|---|---|---|
| 1 | 1 | 4 | 4 |

For the assertions of the text and the steps of proofs, see the columns `status` and `missing` of `coverage/I.tsv`.

## Article II

Numbered statements and their parts: **92 of 106** proved, 12 in part, 2 not provable (conjectures, definitions). These numbers count the rows of `coverage/II.tsv`, where a statement with several parts has several rows. 14 of them belong to numbered remarks and examples, and some others to a remark or an example printed after a statement.

| Rows of the table | as printed | stronger than printed | equivalent, with the equivalence proved | in part | under an extra hypothesis | not formalized | published input | not provable statements | all |
|---|---|---|---|---|---|---|---|---|---|
| numbered statements and their parts | 62 | 17 | 13 | 12 |  |  |  | 2 | 106 |
| assertions of the text | 53 | 7 | 10 | 24 |  | 8 |  | 13 | 115 |
| steps of proofs | 1 |  |  | 1 |  |  |  |  | 2 |

| Statement | Title | Status | Uses |
|---|---|---|---|
| Theorem Z | A test on zeros | proved | OpenAI library |
| Conjecture L | Lifting after dilation | open conjecture, not proved |  |
| Corollary 1.1 | Two substitutions | proved | OpenAI library |
| Corollary 1.2 | Different equations at one point | proved | OpenAI library |
| Main Theorem | Independence and rank at algebraic points | proved | OpenAI library |
| Example 1.3 | Two surviving paths with the same endpoint | proved | OpenAI library |
| Proposition 2.1 | Local criterion | proved | none |
| Lemma 2.2 | Stable extensions of the rational function field | proved | none |
| Proposition 2.3 | A finite divisor test | proved | none |
| Proposition 2.4 | Nonvanishing of the divisor classes | proved | none |
| Example 2.5 | A soluble first equation | proved | none |
| Proposition 2.6 | Independent polynomial inputs | proved | none |
| Example 2.7 | A nonperiodic root | proved | OpenAI library |
| Lemma 2.8 | Testing proportionality on cycles | proved | none |
| Proposition 2.9 | From cycles and poles to the residual tests | proved | none |
| Corollary 2.10 | Specialization under the cycle and pole tests | proved | OpenAI library |
| Example 2.11 | Two cubics on one cycle | proved | none |
| Lemma 3.1 | Polynomials for the parameter nodes | proved | none |
| Lemma 3.2 | Ghost components and reduction | proved | none |
| Lemma 3.3 | Degree bounds for the Witt map | proved in part | none |
| Lemma 3.4 | Triangular form of a Witt level | proved in part | none |
| Proposition 3.5 | Independence of the Witt coordinates | proved | none |
| Lemma 3.6 | Rigidity of the scalar operator | proved | none |
| Lemma 3.7 | Bounded index under projection | proved | none |
| Lemma 3.8 | Witt subgroups with dense level-zero projection | proved | none |
| Lemma 3.9 | Scalar genericity | proved | none |
| Lemma 3.10 | Density of the kernels | proved in part | none |
| Lemma 3.11 | Translation of the locus | proved in part | none |
| Corollary 3.12 | Contact in characteristic zero | proved | OpenAI library |
| Proposition 4.1 | Specialization for a growing family | proved | OpenAI library |
| Lemma 4.2 | A short multiple at the chosen point | proved | none |
| Lemma 4.3 | Heights under affine transport | proved | none |
| Lemma 4.4 | Affine elimination | proved | none |
| Remark 4.5 | Other contracting places | proved | OpenAI library |
| Corollary 5.1 | Lifting within the observed system | proved | OpenAI library |
| Corollary 5.2 | Differential independence | proved | OpenAI library |
| Proposition 5.3 | Labels for a composite base | proved | OpenAI library |
| Example 5.4 | Failure of the separation test | proved | none |
| Corollary 5.5 | Orbits of a single base | proved | OpenAI library |
| Theorem 5.6 | Mixed weights | proved | OpenAI library |
| Remark 5.7 | Scope of the theorem | proved in part | (a) |
| Lemma 5.8 | Divided differences | proved | none |
| Lemma 5.9 | A first scalar dependence | proved in part | none |
| Lemma 5.10 | Genericity of the constant system | proved | none |
| Lemma 5.11 | Joint genericity | proved | none |
| Lemma 5.12 | Independence of the divided differences | proved | OpenAI library |
| Corollary 5.13 | A longer test for the second parameter | proved | OpenAI library |
| Example 5.14 | An obstruction in the third equation | proved | OpenAI library |
| Theorem 6.1 | Uniform depth | proved | none |
| Theorem 6.2 | A criterion for algebraic values | proved | none |
| Corollary 6.3 | Total loss of rank | proved | none |
| Corollary 6.4 | A test on two zero sets | proved | none |
| Proposition 6.5 | Exceptional points for all labels | proved in part | OpenAI library |
| Theorem A.1 | Multiplicity estimate | proved | OpenAI library |
| Lemma A.2 | Comparison under the power map | proved | OpenAI library |
| Lemma A.3 | Finite projection of a graph | proved | OpenAI library |
| Lemma A.4 | Cutting with a prescribed order | proved | OpenAI library |
| Lemma A.5 | Bounds for the Hilbert function | proved | OpenAI library |
| Lemma A.6 | Separation at a bounded degree | proved | OpenAI library |

### Article II: what is missing

| Statement | Part | Status | What is missing |
|---|---|---|---|
| Lemma 3.3 | whole | in part | the length `N` of a block. The article takes `N = 1 + max i` over the labels `m_0 ℓ^i` of the block; Lean takes `N = 1 + ⌊log_ℓ M⌋` with a free bound `M` for the labels, so `N` can be larger (see the note below) |
| Lemma 3.4 | a | in part | the length `N` of a block. The article takes `N = 1 + max i` over the labels `m_0 ℓ^i` of the block; Lean takes `N = 1 + ⌊log_ℓ M⌋` with a free bound `M` for the labels, so `N` can be larger (see the note below) |
| Lemma 3.4 | b | in part | the length `N` of a block. The article takes `N = 1 + max i` over the labels `m_0 ℓ^i` of the block; Lean takes `N = 1 + ⌊log_ℓ M⌋` with a free bound `M` for the labels, so `N` can be larger (see the note below) |
| Lemma 3.4 | c | in part | the length `N` of a block. The article takes `N = 1 + max i` over the labels `m_0 ℓ^i` of the block; Lean takes `N = 1 + ⌊log_ℓ M⌋` with a free bound `M` for the labels, so `N` can be larger (see the note below) |
| Lemma 3.4 | d | in part | the length `N` of a block. The article takes `N = 1 + max i` over the labels `m_0 ℓ^i` of the block; Lean takes `N = 1 + ⌊log_ℓ M⌋` with a free bound `M` for the labels, so `N` can be larger (see the note below) |
| Lemma 3.10 | whole | in part | the length `N` of a block. The article takes `N = 1 + max i` over the labels `m_0 ℓ^i` of the block; Lean takes `N = 1 + ⌊log_ℓ M⌋` with a free bound `M` for the labels, so `N` can be larger (see the note below) |
| Lemma 3.11 | whole | in part | the length `N` of a block. The article takes `N = 1 + max i` over the labels `m_0 ℓ^i` of the block; Lean takes `N = 1 + ⌊log_ℓ M⌋` with a free bound `M` for the labels, so `N` can be larger (see the note below) |
| Remark 5.7 | constant-local | in part | the identification of the constant list with a series of Article I, to which its Theorem 6.3 applies. The two articles are formalized separately and no theorem joins them here |
| Remark 5.7 | constant-face | in part | The rank in the complex disc, quoted from Article I, is not derived from it in Lean. |
| Remark 5.7 | whole | in part | For a constant weight: the coefficient (norm:sub) at j = 1 vanishes, the row of Hasse order one is q a_i Y_1, and the kernels are zero on that coordinate. |
| Lemma 5.9 | joint system | in part | Lean takes `P`, `Q`, `M_0` and `N` common to all variable blocks, while the article takes a product over the blocks with its own data for each |
| Proposition 6.5 | whole | in part | "the word ""computable"": Lean describes the exceptional set by a polynomial that vanishes and a finite matrix with dependent rows, both explicit, and has no algorithm that returns the set" |

**The length `N` of a block.** Lemmas 3.3, 3.4, 3.10 and 3.11 are auxiliary to Corollary 3.12 and to the Main Theorem. Example of the difference: for `q = 2`, `ℓ = 3` and the single label 7 the article has `N = 1` and Lean `N ≥ 2`. Corollary 3.12 and the Main Theorem do not mention `N`, and their Lean statements have no such difference.

### Article II: what is not a statement to prove

The 15 rows with the status `NOT_APPLICABLE`, of every kind of row, by the column `nature`:

| conjecture | open question | definition or condition | remark on a method or on the literature | note on the formalization or on the use of AI |
|---|---|---|---|---|
| 2 | 1 | 7 | 1 | 4 |

For the assertions of the text and the steps of proofs, see the columns `status` and `missing` of `coverage/II.tsv`.

## Algorithms and effectivity

No algorithm is formalized: there is no program, no `Decidable` instance and no statement on computability. The sentences of the articles on algorithms, effective constants and computable sets are in rows with the status `PARTIAL`, whose column `missing` says so: `I:eff:remark`, `I:C:thineff`, `II:C:tests:decidable`, `II:U:profiles:centres`. What Lean proves there is the mathematics behind them: finite criteria, explicit inequalities, and which theorems need a published input.

## The full tables

`coverage/I.tsv` and `coverage/II.tsv` have the printed claims, row by row. The columns:

* `key` names the row; `number`, `label`, `part`, `kind` say where the claim is in the article; `row_type` is `statement` (numbered), `prose` (an assertion of the text) or `proof-step`;
* `status`: `EXACT` (as printed), `STRONGER`, `EQUIVALENT_WITH_PROVED_BRIDGE` (another form, with the equivalence proved in Lean), `PARTIAL`, `CONDITIONAL` (under a hypothesis besides the published inputs, in the column `extra_hypotheses`), `MISSING`, `PUBLISHED_INPUT`, `NOT_APPLICABLE` (not a statement to prove);
* `nature`, for the rows `NOT_APPLICABLE`: conjecture, open question, definition or condition, remark on a method or on the literature, note on the formalization or on the use of AI;
* `description` is the claim, `lean_decls` the declarations that prove it and `lean_modules` their files;
* `comparison` says what the cited declarations state, against the printed claim;
* `extra_hypotheses`; `uses`, the published inputs and the libraries that the declarations use, computed from the compiled proofs (empty for a row without declarations);
* `proof_follows_the_article`: `yes`, `outline`, `no` or `not recorded`. It concerns the proof, not the statement;
* `missing`: for the rows that are not fully proved.

`scripts/verify.sh` checks that every declaration of the table exists, and the column `uses`.

The note of Article I on its formalization also describes the supplement with the proofs of the two inputs, `Supplement.lean`.
