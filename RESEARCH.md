# Research contributions

**Selection.** Can I choose exactly $`p`$ records under a worst-case cost budget? The paper studies additive costs with a specific price for activating each increase. It proposes one reduction for two reciprocal-weight questions, a near-uniform dyadic construction and a faster sweep for a separate unit-charge case. The [priority review](paper/priority.md) traces the earlier budget-gap argument and the remaining uncertainty. Cost alone cannot tell me which records distinguish callers.

**Identity.** The conflict graph and signed balance criterion come from [zero-error coding](https://doi.org/10.3390/e26040338) and [signed graphs](https://doi.org/10.1307/mmj/1028989917). I keep every report’s candidate set fixed and vary what can survive dispatch. The example shows how that changes the receipt size. The solver finds a one-bit code when one exists.

**Replay.** I ask which calls a deterministic investigator can skip after observing part of a transcript. The proposed exact count uses a property of shared evidence losses. Each non-root mask has a cheaper neighbor. Earlier replies can therefore establish the first disagreement without querying every mask tied at its price.

## Citation

Scott Moore (2026). Cite the draft and version you used. For software, include the commit or [release](https://github.com/somoore/The-Alias-Problem/releases) with the [citation metadata](CITATION.cff).

| Working paper | Version | Files |
| --- | --- | --- |
| [Robust Selection Under Reciprocal Cardinality Budgets](paper/selection.md) | 0.1.0 | [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/selection.pdf) · [LaTeX](paper/selection.tex) |
| [The Alias Problem. AI agent identity under delegated authority](paper/paper.md) | 0.2.0 | [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/paper.pdf) · [LaTeX](paper/paper.tex) |
| [Exact Query Complexity of Investigation Replay](paper/replay.md) | 0.1.0 | [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/replay.pdf) · [LaTeX](paper/replay.tex) |

[Earlier combined paper and original theorem numbers](https://github.com/somoore/The-Alias-Problem/blob/65eb61834f09950a8197e71320c0e073f87598cc/paper/paper.md)

## Reproduction

Run `make verify` with [elan](https://github.com/leanprover/elan), Make and Python 3.10+. Lean 4.37.1 is pinned. The report in `verification.txt` includes the [finite tests](experiments/checks.py), [independent checks](experiments/crosscheck.py) and [attempts to break the selection results](experiments/refute.py). With Z3 on the path the same command runs the [optional SMT example](experiments/identity.smt2).

The verifier checks 82 proofs against their [v0.1.0 types](proofs/v0.1.0-types.json) using current definitions. Changes to definitions still need review. The types came from `#check @name` on Lean 4.19.0 with explicit arguments and full names, normalizing private prefixes and unused binders.

Warnings and axioms outside `propext`, `Quot.sound` and `Classical.choice` fail verification. Lean 4.37.1 reports `Classical.choice` for 28 additional declarations. Both versions use all three axioms.

## Theorem-to-proof index

Links point to Lean declarations in this revision. Each row states the boundary of the check.

| Paper | Formal entry points | Scope |
| --- | --- | --- |
| Identity §1, Theorem 1 | [same_candidates](proofs/Alias.lean#L89), [slot_works](proofs/Alias.lean#L54), [no_constant](proofs/Alias.lean#L122), [alias_gap](proofs/Alias.lean#L103), [stable_iff](proofs/Alias.lean#L62) | Candidate equality, sufficiency and separation. The bit counts follow by finite counting. |
| Identity §2, obstruction | [triangle](proofs/Alias.lean#L128), [exact_candidates](proofs/Alias.lean#L394), [uncertain_impossible](proofs/Alias.lean#L430) | Three-way obstruction and concrete uncertain roster. |
| Identity §3, Theorem 2 | [coloring](proofs/Alias.lean#L18), [orientations](proofs/Alias.lean#L30) | Conflicting histories and the orientation condition. |
| Identity §4, solver | [overlap_iff](proofs/Alias.lean#L180), [witness_correct](proofs/Alias.lean#L211), [solve_correct](proofs/Alias.lean#L296), [synthesis](proofs/Alias.lean#L332), [impossible](proofs/Alias.lean#L341), [compiled_passes](proofs/Alias.lean#L358) | Typed rows and generated codes. Parsing, display and runtime remain outside the proofs. |
| Identity §5, delegation | [Generic criterion](proofs/Alias.lean#L18) | Paper example. No end-to-end verification of a broker or grant log. |
| Selection §§1–2, Theorem 1 | [maximum](proofs/Anchor.lean#L125), [unit_iff](proofs/Anchor.lean#L208), [single_iff](proofs/Anchor.lean#L339), [coupled_iff](proofs/Anchor.lean#L360), [from_subset_sum](proofs/Anchor.lean#L414) | Integer reduction, padding and attainability. Source hardness, NP membership, endpoint argument and bit complexity are paper arguments. |
| Selection §3, dyadic proposition | [Finite checks](experiments/checks.py#L93) | Paper proof only. |
| Selection §§4–5, Theorem 2 | [threshold](proofs/Sweep.lean#L92), [clipped](proofs/Sweep.lean#L136), [endpoints](proofs/Sweep.lean#L190), [exchange](proofs/Sweep.lean#L223), [repaired](proofs/Sweep.lean#L253), [exchangeBound](proofs/Sweep.lean#L288) | Natural-number identities and $`p+n`$ swaps on abstract traces. The tighter $`n`$ bound, rational extension, trace realization and runtime are paper arguments. |
| Replay §§1–2, Theorem 1 | [neighbor](proofs/Replay.lean#L100), [connected](proofs/Replay.lean#L141), [upper_bound](proofs/Replay.lean#L205), [exact_certificate](proofs/Replay.lean#L290), [identical](proofs/Replay.lean#L306), [access_iff](proofs/Replay.lean#L312) | Witness sufficiency and necessity on a completion. The paper supplies finite counting and the adaptive transcript argument. |

## Open questions

- Does reciprocal selection admit a useful algorithm with bounded precision?
- Which changes to a roster preserve a one-bit code?
- How much replay can we reuse when responses depend on time or order?
