# Research contributions

**Selection.** Can I choose exactly $`p`$ records under a worst-case cost budget? The paper studies additive costs with a specific price for activating each increase. It proposes one reduction for two reciprocal-weight questions, a near-uniform dyadic construction and a faster sweep for a separate unit-charge case. The [priority review](paper/priority.md) traces the earlier budget-gap argument and the remaining uncertainty. Cost alone cannot tell me which records distinguish callers.

**Identity.** The conflict graph and signed balance criterion come from [zero-error coding](https://doi.org/10.3390/e26040338) and [signed graphs](https://doi.org/10.1307/mmj/1028989917). I keep every report’s candidate set fixed and vary what can survive dispatch. The example shows how that changes the receipt size. The solver finds a one-bit code when one exists.

**Replay.** I ask which calls a deterministic investigator can skip after observing part of a transcript. The proposed exact count uses a property of shared evidence losses. Each non-root mask has a cheaper neighbor. Earlier replies can therefore establish the first disagreement without querying every mask tied at its price.

## Citation

Scott Moore (2026). Cite the draft and version you used. For software, include the commit or [release](https://github.com/somoore/The-Alias-Problem/releases) with the [citation metadata](CITATION.cff).

| Working paper | Version | Files |
| --- | --- | --- |
| [Robust Selection Under Reciprocal Cardinality Budgets](paper/selection.md) | 0.1.1 | [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/selection.pdf) · [LaTeX](paper/selection.tex) |
| [The Alias Problem. AI agent identity under delegated authority](paper/paper.md) | 0.2.0 | [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/paper.pdf) · [LaTeX](paper/paper.tex) |
| [Exact Query Complexity of Investigation Replay](paper/replay.md) | 0.1.0 | [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/replay.pdf) · [LaTeX](paper/replay.tex) |

[Earlier combined paper and original theorem numbers](https://github.com/somoore/The-Alias-Problem/blob/65eb61834f09950a8197e71320c0e073f87598cc/paper/paper.md)

## Reproduction

Run `make verify` with [elan](https://github.com/leanprover/elan), Git, Make, curl and Python 3.10+. Allow several minutes and several GB for the first build. Lake fetches the [pinned dependencies](lake-manifest.json) and the required Mathlib cache. Later runs reuse the build.

Lean 4.37.1 checks the original 82 proofs against their [v0.1.0 types](proofs/v0.1.0-types.json) using current definitions. The [audit](verification/Audit.lean) checks every project module, including private proofs, and pins the main conclusions to CSLib’s `NPComplete`. Changing the definitions still requires review.

Warnings in the proofs or axioms outside `propext`, `Quot.sound` and `Classical.choice` fail verification. The report in `verification.txt` also covers [experiments](experiments/checks.py), [cross-checks](experiments/crosscheck.py) and [negative controls](experiments/refute.py). The [SMT example](experiments/identity.smt2) runs when Z3 is on the path.

## Theorem-to-proof index

The hardness proofs use [binary SUBSET SUM in CSLib Frontier](https://github.com/cslib-community/cslib-frontier/blob/061333a4d0af8cc65a1521ac3e6fb79d9cd52e3b/CslibFrontier/Computability/Complexity/Problems/SubsetSum.lean#L592). The formal statements concern encoded records. They make no claim about an external file parser or research priority.

| Paper | Formal entry points | Scope |
| --- | --- | --- |
| Identity §1, Theorem 1 | [same_candidates](proofs/Alias.lean#L89), [slot_works](proofs/Alias.lean#L54), [no_constant](proofs/Alias.lean#L122), [alias_gap](proofs/Alias.lean#L103), [stable_iff](proofs/Alias.lean#L62) | Candidate equality, sufficiency and separation. The bit counts follow by finite counting. |
| Identity §2, obstruction | [triangle](proofs/Alias.lean#L128), [exact_candidates](proofs/Alias.lean#L394), [uncertain_impossible](proofs/Alias.lean#L430) | Three-way obstruction and concrete uncertain roster. |
| Identity §3, Theorem 2 | [coloring](proofs/Alias.lean#L18), [orientations](proofs/Alias.lean#L30) | Conflicting histories and the orientation condition. |
| Identity §4, solver | [overlap_iff](proofs/Alias.lean#L180), [witness_correct](proofs/Alias.lean#L211), [solve_correct](proofs/Alias.lean#L296), [synthesis](proofs/Alias.lean#L332), [impossible](proofs/Alias.lean#L341), [compiled_passes](proofs/Alias.lean#L358) | Typed rows and generated codes. Parsing, display and runtime remain outside the proofs. |
| Identity §5, delegation | [Generic criterion](proofs/Alias.lean#L18) | Paper example. No end-to-end verification of a broker or grant log. |
| Selection §1, model | [continuous_iff](proofs/Continuous.lean#L220), [attained](proofs/Continuous.lean#L191), [convert_iff](proofs/Fractions.lean#L210) | Real perturbations on every row, reciprocal spending, attained maximum and conversion from separate binary fractions. |
| Selection §1, NP membership | [best](proofs/Prefix.lean#L122), [verifier_time](proofs/Membership.lean#L184), [mem_np](proofs/Membership.lean#L199) | Two masks of total length $`2n`$. A polynomial-time verifier checks every affordable prefix after sorting. |
| Selection §2, reduction | [from_subset_sum](proofs/Anchor.lean#L414), [padded_iff](proofs/Bridge.lean#L216), [transform_iff](proofs/Bridge.lean#L233), [padded_widths](proofs/Widths.lean#L199), [reduction_time](proofs/ReductionTime.lean#L49) | Padding, both masks, all allowed overlap bounds, zero targets, binary widths and polynomial running time. |
| Selection, Theorem 1 | [single_npComplete](proofs/Completeness.lean#L36), [coupled_npComplete](proofs/Completeness.lean#L39), [fixed_one_npComplete](proofs/Completeness.lean#L73), [np_complete](proofs/Fractions.lean#L242) | Both decisions at budget one, also with $`k=1`$ fixed in the coupled case. The fraction theorem covers arbitrary budgets as well. |
| Selection §3, dyadic proposition | [price_gap](proofs/DyadicBounds.lean#L243), [decision_iff](proofs/DyadicDecision.lean#L165), [near_real](proofs/NearProof.lean#L82), [reduction_time](proofs/DyadicTime.lean#L46), [np_complete](proofs/DyadicComplete.lean#L49) | Both families with strict real proximity bounds and a shared power-of-two cost denominator. Charge denominators can be arbitrary. |
| Selection §§4–5, Theorem 2 | [threshold](proofs/Sweep.lean#L92), [clipped](proofs/Sweep.lean#L136), [endpoints](proofs/Sweep.lean#L190), [exchange](proofs/Sweep.lean#L223), [repaired](proofs/Sweep.lean#L253), [exchangeBound](proofs/Sweep.lean#L288) | Natural-number identities and $`p+n`$ swaps on abstract traces. The tighter $`n`$ bound, rational extension, trace realization and runtime are paper arguments. |
| Replay §§1–2, Theorem 1 | [neighbor](proofs/Replay.lean#L100), [connected](proofs/Replay.lean#L141), [upper_bound](proofs/Replay.lean#L205), [exact_certificate](proofs/Replay.lean#L290), [identical](proofs/Replay.lean#L306), [access_iff](proofs/Replay.lean#L312) | Witness sufficiency and necessity on a completion. The paper supplies finite counting and the adaptive transcript argument. |

## Open questions

- Does reciprocal selection admit a useful algorithm with bounded precision?
- Which changes to a roster preserve a one-bit code?
- How much replay can we reuse when responses depend on time or order?
