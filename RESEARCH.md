# Research contributions

**Scott Moore** · Security researcher<br>
23 December 2026<br>
Working papers awaiting peer review

I study what a record establishes about a caller and how an investigation changes when records go missing. The selection paper addresses a separate optimization problem. These are proposed contributions. Priority remains open.

[Proof index](#theorem-to-proof-index) · [Reproduction](#reproduction) · [Citation](#citation)

## Working papers

### [The Alias Problem. Identifying the caller and grants behind one request](paper/paper.md)

Version 0.3.0 · [PDF](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Proofs](#agent-identity-proofs)

In the three-agent example, each report names two possible callers. The conflicts form a triangle, so a receipt needs three possible symbols. The [one-way list problem](https://doi.org/10.4230/LIPIcs.TQC.2015.206) explains the general lower bound under unrestricted drift.

I apply established coding and graph results to receipts issued before a report is known. I give a parity test, a Lean solver for one-bit receipts and a criterion for retaining grant records along a fixed path. The gateway needs a trustworthy way to distinguish callers.

In a [local MCP experiment](experiments/mcp/README.md), reversing two workers’ calls left the same service log. The gateway could distinguish the workers from their pipes. The alternative roster policies are modeled.

### [Exact Query Complexity of Investigation Replay](paper/replay.md)

Version 0.1.3 · [PDF](paper/replay.pdf) · [LaTeX](paper/replay.tex) · [Proofs](#investigation-replay-proofs)

A [decision-tree argument](https://doi.org/10.1016/S0304-3975(01)00144-X) shows why some calls are unavoidable. I use a property of shared evidence losses to recover a cheapest disagreement. Each non-root mask has a cheaper neighbor, so no new call is needed at the cutoff.

The count is a worst case. As replies come in, a cheaper disagreement can rule out pending calls. A consistent observer can still be wrong.

### [Robust Selection Under Reciprocal Cardinality Budgets](paper/selection.md)

Version 0.1.4 · [PDF](paper/selection.pdf) · [LaTeX](paper/selection.tex) · [Proofs](#robust-selection-proofs)

[Lhomme et al.](https://doi.org/10.1016/j.tcs.2026.116269) ask about two selection problems with reciprocal charges in Section 5. I use one reduction to prove both threshold problems NP-complete at budget one. A second reduction works even when the deviations are nearly equal dyadic numbers.

For the single family with unit charges, the sweep takes $`O(n\log n)`$ operations under a streaming model with unit-cost exact arithmetic and indexing. The [model comparison and search record](paper/priority.md) explain which results were already known.

## Citation

Cite Scott Moore (2026), the paper title and the version you read. For software, include the commit or [release](https://github.com/somoore/The-Alias-Problem/releases) with the [citation metadata](CITATION.cff).

[Earlier combined paper and original theorem numbers](https://github.com/somoore/The-Alias-Problem/blob/65eb61834f09950a8197e71320c0e073f87598cc/paper/paper.md)

## Reproduction

Install [elan](https://github.com/leanprover/elan), Git, Make, curl and Python 3.10 or later with pip. From the repository root, run

```sh
make verify
```

Allow several minutes and several GB for the first build. Lake fetches the [pinned dependencies](lake-manifest.json) and the required Mathlib cache. Later runs reuse the build.

If the Mathlib cache is unreachable, run `make verify USE_MATHLIB_CACHE=0`. Lake builds missing dependencies from source. This takes longer and runs the same checks.

Read `verification.txt` locally or open the [GitHub Actions run summary](https://github.com/somoore/The-Alias-Problem/actions/workflows/verify.yml). If a check fails, include the commit, command and first failing example in your report.

### What the checks cover

**Lean 4.37.1** checks the original 82 proofs against their [v0.1.0 statements](proofs/v0.1.0-types.json) using the current definitions. The [audit](verification/Audit.lean) covers all local proof modules, including private proofs. Warnings and axioms beyond `propext`, `Quot.sound` and `Classical.choice` fail the build.

**Kernel replay and Nanoda.** The [verifier](verify.py) replays each module with `leanchecker`. Nanoda checks 25 exported results and their dependencies. CI requires both checks. Local builds report a skip if Nanoda or `leanexport` is missing. All checkers share the same definitions, which need human review.

**Experiments.** The [examples](experiments/checks.py), [exhaustive comparisons](experiments/crosscheck.py) and [negative controls](experiments/refute.py) use synthetic inputs. Finite tests can expose an error but cannot establish a general claim.

**SMT.** The [identity example](experiments/identity.smt2) requires four exact Z3 answers. If `z3` is missing, pip installs a [hash-pinned binary](verification/z3.txt) in a temporary directory.

**Local MCP case.** After [installing the SDK](experiments/mcp/README.md), run `make case-study`. This separate target launches the workers and service, compares the results with the saved traces and runs the Lean checker on all three tables.

### Local archive and PDFs

From a clean Git checkout, `make archive` reruns verification and builds a local ZIP with the commit ID, papers, proofs, tests, report and SHA-256 checksums. It uploads nothing.

To rebuild a PDF, run `pdflatex` twice on its source in `paper/`. Use a TeX distribution with Latin Modern, Charter, AMS math and symbols, booktabs, xcolor, fancyhdr, microtype, geometry and hyperref.

## Theorem-to-proof index

[Agent identity](#agent-identity-proofs) · [Investigation replay](#investigation-replay-proofs) · [Robust selection](#robust-selection-proofs)

Each link opens the corresponding Lean declaration or source file.

### Agent identity proofs

#### §1 · Theorem 1 and receipt size

Each report has the same candidates in both models. One bit identifies the caller when the ordered pair survives. Unrestricted drift can require more.

[same_candidates](proofs/Alias.lean#L89) · [slot_works](proofs/Alias.lean#L54)<br>
[no_constant](proofs/Alias.lean#L122) · [alias_gap](proofs/Alias.lean#L103) · [stable_iff](proofs/Alias.lean#L62)

For $`n\ge 2`$ agents, separate proofs give the minimum alphabet sizes and exact fixed-length bit counts.

[shared_alphabet](proofs/Receipt.lean#L12) · [drift_alphabet](proofs/Receipt.lean#L24)<br>
[receipt_bits](proofs/Receipt.lean#L36)

#### §2 · Three-agent obstruction

Three conflicting histories defeat every one-bit rule. The concrete roster has just two candidates per report.

[triangle](proofs/Alias.lean#L128) · [exact_candidates](proofs/Alias.lean#L394)<br>
[uncertain_impossible](proofs/Alias.lean#L430)

#### §3 · Theorem 2

A code must separate conflicting histories. The orientation condition specializes this criterion to pairs.

[coloring](proofs/Alias.lean#L18) · [orientations](proofs/Alias.lean#L30)

#### §4 · Solver

The solver checks typed rows and constructs codes. Parsing, display and runtime remain outside the proofs.

[overlap_iff](proofs/Alias.lean#L180) · [witness_correct](proofs/Alias.lean#L211)<br>
[solve_correct](proofs/Alias.lean#L296) · [synthesis](proofs/Alias.lean#L332)<br>
[impossible](proofs/Alias.lean#L341) · [compiled_passes](proofs/Alias.lean#L358)

#### §5 · Delegation

No encoder can distinguish grants with the same input and a shared report. The actual broker and log are outside the model.

[hidden_grant](proofs/Receipt.lean#L48)

#### §8 · Grants along a fixed path

With one grant per hop, the retained records must distinguish every conflicting pair of paths with the same actors and a shared report. The two-hop example fixes the first grant and varies the second.

[hidden_hop](proofs/HopGrants.lean#L27) · [compose](proofs/HopGrants.lean#L37) · [selected_iff](proofs/HopGrants.lean#L52)<br>
[actors_alone_fail](proofs/HopGrants.lean#L92) · [keep_second_iff](proofs/HopGrants.lean#L99) · [second_bit_suffices](proofs/HopGrants.lean#L117)

### Investigation replay proofs

#### §§1–2 · Comparison graph

The graph determines which masks are connected, how to recover a measured witness and which calls a single completion can force.

[neighbor](proofs/Replay.lean#L100) · [connected](proofs/Replay.lean#L141)<br>
[upper_bound](proofs/Replay.lean#L205) · [exact_certificate](proofs/Replay.lean#L290)<br>
[access_iff](proofs/Replay.lean#L312)

#### §2 · Theorem 1

The exact worst-case bound counts distinct new calls, even when a deterministic strategy adapts to earlier answers. It covers positive integer prices and identical starts. The proof uses classical choice and gives no implementation runtime.

[unchanged](proofs/ReplayAdaptive.lean#L38) · [minimax](proofs/ReplayAdaptive.lean#L198)<br>
[minimax_iff](proofs/ReplayAdaptive.lean#L224) · [identical_exact](proofs/ReplayAdaptive.lean#L246)<br>
[additive_minimax](proofs/ReplayAdaptive.lean#L269)

### Robust selection proofs

The reductions use [binary SUBSET SUM in CSLib Frontier](https://github.com/cslib-community/cslib-frontier/blob/061333a4d0af8cc65a1521ac3e6fb79d9cd52e3b/CslibFrontier/Computability/Complexity/Problems/SubsetSum.lean#L592). The proofs cover encoded records. File parsing and research priority remain outside their scope.

#### §1 · Model and optimization

The adversary can make real-valued increases on any row. Each positive increase costs $`1/d_i`$ of the budget. The worst cost is attained. The conversion handles separate binary fractions.

[continuous_iff](proofs/Continuous.lean#L220) · [attained](proofs/Continuous.lean#L191) · [convert_iff](proofs/Fractions.lean#L210)

The minimum is attained. Comparing it with the rational threshold gives the same decision problem.

[minimum_exists](proofs/Optimum.lean#L46) · [threshold_matches](proofs/Optimum.lean#L88)<br>
[threshold_npComplete](proofs/Optimum.lean#L102)

#### §1 · Membership in NP

Two masks use $`2n`$ bits in total. After sorting, a polynomial-time verifier checks every affordable prefix.

[best](proofs/Prefix.lean#L122) · [verifier_time](proofs/Membership.lean#L184) · [mem_np](proofs/Membership.lean#L199)

#### §2 · Anchor reduction

The reduction covers padding, both masks, all allowed overlap bounds and zero targets. The size and time bounds account for binary encoding.

[from_subset_sum](proofs/Anchor.lean#L414) · [padded_iff](proofs/Bridge.lean#L216)<br>
[transform_iff](proofs/Bridge.lean#L233) · [padded_widths](proofs/Widths.lean#L199)<br>
[reduction_time](proofs/ReductionTime.lean#L49)

#### §§1–2 · Theorem 1

Both decisions are NP-complete at budget one, including fixed $`k=1`$ in the coupled case. The fraction theorem also covers arbitrary positive budgets.

[single_npComplete](proofs/Completeness.lean#L36) · [coupled_npComplete](proofs/Completeness.lean#L39)<br>
[fixed_one_npComplete](proofs/Completeness.lean#L73) · [np_complete](proofs/Fractions.lean#L242)

#### §3 · Dyadic proposition

The reduction for each family meets the strict proximity bounds using a shared power-of-two cost denominator. Charge denominators can be arbitrary.

[price_gap](proofs/DyadicBounds.lean#L243) · [decision_iff](proofs/DyadicDecision.lean#L165)<br>
[near_real](proofs/NearProof.lean#L82) · [reduction_time](proofs/DyadicTime.lean#L46) · [np_complete](proofs/DyadicComplete.lean#L49)

#### §§4–5 · Theorem 2

With real costs and unit charges, the sweep finds an optimal plan using at most $`n`$ strict swaps. The proof retains the full log of at most $`2n+1`$ snapshots.

[swap_bound](proofs/SweepEvents.lean#L154) · [switch_bound](proofs/SweepOptimal.lean#L81)<br>
[Scan.best](proofs/SweepOptimal.lean#L161) · [scan_optimal](proofs/SweepPlan.lean#L217) · [selection](proofs/SweepPlan.lean#L233)

The unit-charge budget rounds down. For positive deviations the discrete and continuous unit-charge formulations agree.

[floor_budget](proofs/SweepPlan.lean#L252) · [endpoint_iff](proofs/SweepPlan.lean#L263)<br>
[earlier integer proofs](proofs/Sweep.lean)

#### §§5 and 7 · Heap algorithm and cost

The heap algorithm returns an optimal selection and a worst-case perturbation. The [streaming model](proofs/SweepCost.lean) counts at most $`16n`$ heap operations, including four sorts.

[heap_selection](proofs/SweepResult.lean#L122) · [heap_bounds](proofs/SweepResult.lean#L133)

Lean uses noncomputable definitions over the reals. It bounds the operation counts and the formulas `Budget.work` and `Budget.space`. The model assumes constant-time exact arithmetic, comparisons and indexing. It excludes the full proof log, bit costs and Python runtime.
