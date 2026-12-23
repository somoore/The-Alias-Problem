# Research contributions

Scott Moore · Security researcher · 23 December 2026

These are working papers awaiting peer review. Here is what I think each adds and where to check it. I have not established priority.

**Selection.** [Lhomme et al.](https://doi.org/10.1016/j.tcs.2026.116269) ask about two selection problems with reciprocal charges in Section 5. One reduction covers both threshold problems. A second works even for nearly equal dyadic deviations. For a separate unit-charge problem, I compare my sweep with their Theorem 1. The [model comparison and search record](paper/priority.md) explain what earlier reductions already do.

**Identity.** The [one-way list problem](https://doi.org/10.4230/LIPIcs.TQC.2015.206) explains the lower bound under drift. My comparison keeps every report’s candidates fixed and changes what survives dispatch. The solver checks whether one extra bit can identify the caller. It assumes the broker already knows who sent the request.

**Replay.** A [decision-tree argument](https://doi.org/10.1016/S0304-3975(01)00144-X) shows why certain calls are necessary. The step I propose is specific to shared evidence losses. Every non-root mask has a cheaper neighbor, so I can find a cheapest disagreement without new calls at the cutoff. This counts deterministic queries. It says nothing about whether an answer is true.

## Citation

Scott Moore (2026). Cite the draft and version you used. For software, include the commit or [release](https://github.com/somoore/The-Alias-Problem/releases) with the [citation metadata](CITATION.cff).

| Working paper | Version | Files |
| --- | --- | --- |
| [Robust Selection Under Reciprocal Cardinality Budgets](paper/selection.md) | 0.1.3 | [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/selection.pdf) · [LaTeX](paper/selection.tex) |
| [The Alias Problem. AI agent identity under delegated authority](paper/paper.md) | 0.2.1 | [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/paper.pdf) · [LaTeX](paper/paper.tex) |
| [Exact Query Complexity of Investigation Replay](paper/replay.md) | 0.1.1 | [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/replay.pdf) · [LaTeX](paper/replay.tex) |

[Earlier combined paper and original theorem numbers](https://github.com/somoore/The-Alias-Problem/blob/65eb61834f09950a8197e71320c0e073f87598cc/paper/paper.md)

## Reproduction

Run `make verify` with [elan](https://github.com/leanprover/elan), Git, Make, curl and Python 3.10+ with pip. Allow several minutes and several GB for the first build. Lake fetches the [pinned dependencies](lake-manifest.json) and the required Mathlib cache. Later runs reuse the build.

The [verification report](https://github.com/somoore/The-Alias-Problem/actions/workflows/verify.yml) appears in each run summary. Locally, read `verification.txt`. For a review, include the commit, command and first failing example.

1. Lean 4.37.1 checks the original 82 proofs against their [v0.1.0 statements](proofs/v0.1.0-types.json) with current definitions. The [audit](verification/Audit.lean) checks all local proof modules, including private proofs. Warnings or dependencies on axioms beyond `propext`, `Quot.sound` and `Classical.choice` fail the build.
2. [The verifier](verify.py) replays each module with `leanchecker`. Nanoda checks 19 exported results and their dependencies. CI requires both checks. Local builds report a skip if the toolchain lacks Nanoda or `leanexport`. All checkers rely on the same definitions. Those definitions need human review.
3. The [experiments](experiments/checks.py), [small exhaustive comparisons](experiments/crosscheck.py) and [negative controls](experiments/refute.py) use synthetic examples. The [SMT example](experiments/identity.smt2) requires four exact Z3 answers. If `z3` is missing, pip installs a [hash-pinned binary](verification/z3.txt) in a temporary directory. Finite tests can reveal a mistake but cannot prove a general claim.

From a clean Git checkout, `make archive` reruns verification and builds a local ZIP with the source commit, papers, proof files, tests, report and SHA-256 checksums. It uploads nothing.

To rebuild a PDF, run `pdflatex` twice on its source in `paper/` with a TeX distribution that includes Latin Modern, AMS, TikZ, booktabs, fancyhdr, geometry and hyperref.

## Theorem-to-proof index

The hardness proofs use [binary SUBSET SUM in CSLib Frontier](https://github.com/cslib-community/cslib-frontier/blob/061333a4d0af8cc65a1521ac3e6fb79d9cd52e3b/CslibFrontier/Computability/Complexity/Problems/SubsetSum.lean#L592). The formal statements concern encoded records. They make no claim about an external file parser or research priority.

| Paper | Formal entry points | Scope |
| --- | --- | --- |
| Identity §1, Theorem 1 | [same_candidates](proofs/Alias.lean#L89), [slot_works](proofs/Alias.lean#L54), [no_constant](proofs/Alias.lean#L122), [alias_gap](proofs/Alias.lean#L103), [stable_iff](proofs/Alias.lean#L62) | Candidate equality, sufficiency and separation. The two bit counts are checked separately below. |
| Identity §1, bit counts | [shared_alphabet](proofs/Receipt.lean#L12), [drift_alphabet](proofs/Receipt.lean#L24), [receipt_bits](proofs/Receipt.lean#L36) | Exact alphabet and fixed-length bit costs for two or more agents. |
| Identity §2, obstruction | [triangle](proofs/Alias.lean#L128), [exact_candidates](proofs/Alias.lean#L394), [uncertain_impossible](proofs/Alias.lean#L430) | Three-way obstruction and concrete uncertain roster. |
| Identity §3, Theorem 2 | [coloring](proofs/Alias.lean#L18), [orientations](proofs/Alias.lean#L30) | Conflicting histories and the orientation condition. |
| Identity §4, solver | [overlap_iff](proofs/Alias.lean#L180), [witness_correct](proofs/Alias.lean#L211), [solve_correct](proofs/Alias.lean#L296), [synthesis](proofs/Alias.lean#L332), [impossible](proofs/Alias.lean#L341), [compiled_passes](proofs/Alias.lean#L358) | Typed rows and generated codes. Parsing, display and runtime remain outside the proofs. |
| Identity §5, delegation | [hidden_grant](proofs/Receipt.lean#L48) | No encoder can distinguish grants with the same input and a shared report. The actual broker and log are outside the model. |
| Selection §1, model | [continuous_iff](proofs/Continuous.lean#L220), [attained](proofs/Continuous.lean#L191), [convert_iff](proofs/Fractions.lean#L210) | Real perturbations on every row, reciprocal spending, attained maximum and conversion from separate binary fractions. |
| Selection §1, optimization | [minimum_exists](proofs/Optimum.lean#L46), [threshold_matches](proofs/Optimum.lean#L88), [threshold_npComplete](proofs/Optimum.lean#L102) | The minimum is attained. Comparing it with the rational threshold gives the same decision problem. |
| Selection §1, NP membership | [best](proofs/Prefix.lean#L122), [verifier_time](proofs/Membership.lean#L184), [mem_np](proofs/Membership.lean#L199) | Two masks of total length $`2n`$. A polynomial-time verifier checks every affordable prefix after sorting. |
| Selection §2, reduction | [from_subset_sum](proofs/Anchor.lean#L414), [padded_iff](proofs/Bridge.lean#L216), [transform_iff](proofs/Bridge.lean#L233), [padded_widths](proofs/Widths.lean#L199), [reduction_time](proofs/ReductionTime.lean#L49) | Padding, both masks, all allowed overlap bounds, zero targets, binary widths and polynomial running time. |
| Selection, Theorem 1 | [single_npComplete](proofs/Completeness.lean#L36), [coupled_npComplete](proofs/Completeness.lean#L39), [fixed_one_npComplete](proofs/Completeness.lean#L73), [np_complete](proofs/Fractions.lean#L242) | Both decisions at budget one, also with $`k=1`$ fixed in the coupled case. The fraction theorem covers arbitrary budgets as well. |
| Selection §3, dyadic proposition | [price_gap](proofs/DyadicBounds.lean#L243), [decision_iff](proofs/DyadicDecision.lean#L165), [near_real](proofs/NearProof.lean#L82), [reduction_time](proofs/DyadicTime.lean#L46), [np_complete](proofs/DyadicComplete.lean#L49) | Both families with strict real proximity bounds and a shared power-of-two cost denominator. Charge denominators can be arbitrary. |
| Selection §§4–5, Theorem 2 | [swap_bound](proofs/SweepEvents.lean#L154), [switch_bound](proofs/SweepOptimal.lean#L81), [Scan.best](proofs/SweepOptimal.lean#L161), [scan_optimal](proofs/SweepPlan.lean#L217), [selection](proofs/SweepPlan.lean#L233) | Optimal plan for real costs and unit charges, at most $`n`$ strict swaps and $`2n+1`$ snapshots. The mathematical log retains all snapshots. |
| Selection §4, variants | [floor_budget](proofs/SweepPlan.lean#L252), [endpoint_iff](proofs/SweepPlan.lean#L263), [earlier integer proofs](proofs/Sweep.lean) | Rounding the budget down and equivalence of discrete and continuous unit charges for positive deviations. |
| Replay §§1–2, geometry | [neighbor](proofs/Replay.lean#L100), [connected](proofs/Replay.lean#L141), [upper_bound](proofs/Replay.lean#L205), [exact_certificate](proofs/Replay.lean#L290), [access_iff](proofs/Replay.lean#L312) | Components, measured witnesses and masks forced by a single completion. |
| Replay, Theorem 1 | [unchanged](proofs/ReplayAdaptive.lean#L38), [minimax](proofs/ReplayAdaptive.lean#L198), [minimax_iff](proofs/ReplayAdaptive.lean#L224), [identical_exact](proofs/ReplayAdaptive.lean#L246), [additive_minimax](proofs/ReplayAdaptive.lean#L269) | Exact adaptive bound, including distinct new calls, positive integer prices and identical starts. The proof uses classical choice. It gives no implementation runtime. |
