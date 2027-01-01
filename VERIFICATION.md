# Verification status

This is a private review snapshot. Keep the manuscript checks and the formal checks separate.

| Item | Evidence at assembly |
|---|---|
| I-R9 and II-R11 | Both PDFs and all 37 TeX files match the [canonical checksums](papers/SHA256SUMS). |
| Lean sources | Frozen layer from the research project, revision `57950c3`, assembled using the distribution generator at `d3625c3`. Lean 4.34.1, Mathlib `d13f23b7`. |
| Source integrity | Static checks on 5,387 modules. Neither article's entry point reaches a module belonging solely to the other article. |
| Public names | [306 source entries](lean/INDEX.md), including aliases and equivalent formulations. The selected audit covers 172 names. These numbers do not count printed theorems. |
| Coverage | Partial. The historical comparison in [COVERAGE.md](lean/COVERAGE.md) is not a measurement of this snapshot. |
| Combined clean build | Pending for this exact export. No new reference transcript is claimed. |
| Human comparison | Pending for the updated statements and their correspondence to the manuscripts. |

## Items for final review

* Check the finite-trace argument in Article I, Section 9, and the hypotheses and order of choices in its auxiliary estimates.
* Check Article II, Theorem 5.6 and the scope of Section 4.5. Treat the computability claims in Section 6 separately from the existence statements.
* Check the exact uses of Evertse and Matveev and the licensing notices for the supplementary Lean libraries.
* Reconcile the current coverage table, rerun the clean builds and audits, then update the formal verification and AI statements with the author's approval.

The manuscript files are preserved as supplied. Their notes on verification predate this export. The project does not claim that a Lean proof checks the wording of the corresponding printed statement.
