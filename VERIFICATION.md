# Verification status

This is a private review snapshot. Keep the manuscript checks and the formal checks separate.

| Item | Evidence at assembly |
|---|---|
| I-R9.5 and II-R11.2 | Both PDFs and all 37 TeX files match the [canonical checksums](papers/SHA256SUMS). |
| Lean sources | Frozen layer from the research project, revision `57950c3`, assembled using the distribution generator at `d3625c3`. Lean 4.34.1, Mathlib `d13f23b7`. |
| Source integrity | Static checks on 5,387 modules. Neither article's entry point reaches a module belonging solely to the other article. |
| Public names | [306 source entries](lean/INDEX.md), including aliases and equivalent formulations. The selected audit covers 172 names. These numbers do not count printed theorems. |
| Coverage | Partial. The historical comparison in [COVERAGE.md](lean/COVERAGE.md) is not a measurement of this snapshot. |
| Combined clean build | Pending for this exact export. No new reference transcript is claimed. |
| Human comparison | Pending for the updated statements and their correspondence to the manuscripts. |

## Items for final review

* Check the selection of infinite prime sets in Article I, Corollary 1.3 (page 8). The joint assertion uses one common contracting place or the stated complex hypothesis. This result is outside the present Lean export.
* Check the finite-trace argument in Article I, Section 9, and the hypotheses and order of choices in its auxiliary estimates.
* Check Article II, Theorem 5.6 and the scope of Section 4.5. Treat the computability claims in Section 6 separately from the existence statements.
* Check the exact uses of Evertse and Matveev and the licensing notices for the supplementary Lean libraries.
* Reconcile the current coverage table, rerun the clean builds and audits, then update the formal verification and AI statements with the author's approval.

## Changes since `4bc53ee`

Article I adds Corollary 1.3 on infinite sets of primes and clarifies the choice of place in Theorem 2.1(c), the finite-trace criterion and the indexing in Proposition 9.3. Article II states the main restrictions in the abstract and labels the opening test on zeros as Theorem Z. Its proof follows Corollary 6.4. Earlier numbered results retain their numbers.

Both articles describe the use of AI and the scope of the Lean formalization in the note before the references. The tools used included ChatGPT, Codex and Claude. The author has reviewed Article I. Review of the additions to Article II remains pending. The Lean sources are unchanged.
