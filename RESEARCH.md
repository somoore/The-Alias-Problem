# Research contributions

[Paper](paper.md) · [References](paper.md#references) · [Experiments](checks.py)

## What changes when a roster can drift?

Suppose the reviewer sees the pair (Ash, Birch). In one system the broker saw exactly that order. In another, the broker might have seen (Birch, Cedar) before the report changed. A receipt saying “first slot” now fits two different callers. The practical question is which histories can still produce the same report **and** the same receipt.

The claims below are proposals for review. An earlier result under equivalent assumptions would change the novelty assessment.

| Established work | What this preview adds or tests |
| --- | --- |
| [Witsenhausen](https://ieeexplore.ieee.org/document/1055607/) connects zero-error coding to graph coloring. [Charpenay et al.](https://doi.org/10.3390/e26040338) study side information design. | Hold each report’s candidate set fixed and vary what the issuer can see. The minimum alphabet changes from 2 to n under unrestricted drift. The coloring criterion is established mathematics. |
| [Harary](https://doi.org/10.1307/mmj/1028989917) gives the signed graph balance framework. | Apply parity constraints to roster order. For finite rows with wildcard fields, the solver constructs a bit assignment or establishes impossibility. |
| The [delegation](https://arxiv.org/abs/2606.09692) and [origin](https://arxiv.org/abs/2612.35142) papers motivate separate attribution targets. | Ask whether the same receipt separates conflicting grants as well as conflicting callers. Section 5 gives a counterexample to inferring the grant from the caller alone. |
| [Lhomme et al., §5](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf) leave two continuous cardinality cases open for reciprocal weights. | A common reduction proposes NP-completeness for both decisions. Any positive increase pays the full reciprocal charge. The argument does not cover proportional charging or establish general hardness of attribution. |
| [Bertsimas and Sim](https://doi.org/10.1007/s10107-003-0396-4) provide the budgeted uncertainty background. | For single selection with unit charges, maintain the best p items through threshold changes. The proposed running time counts exact comparisons and arithmetic operations. |
| The replay argument uses connected components and indistinguishable completions. | With frozen deterministic replies and reusable masks, a cutoff from the existing transcript gives an exact worst-case count of additional calls. Computing the masks can still take exponential work. |

## Theorem-to-proof index

Links point to Lean declarations in this revision. Each row states the boundary of the check.

| Paper | Formal entry points | Scope |
| --- | --- | --- |
| §1, Theorem 1 | [same_candidates](Alias.lean#L89), [slot_works](Alias.lean#L54), [no_constant](Alias.lean#L122), [alias_gap](Alias.lean#L103), [stable_iff](Alias.lean#L62) | Candidate equality, sufficiency and separation. The bit counts follow by finite counting. |
| §2, obstruction | [triangle](Alias.lean#L128), [exact_candidates](Alias.lean#L394), [uncertain_impossible](Alias.lean#L430) | Three-way obstruction and concrete uncertain roster. |
| §3, Theorem 2 | [coloring](Alias.lean#L18), [orientations](Alias.lean#L30) | Conflicting histories and the orientation condition. |
| §4, solver | [overlap_iff](Alias.lean#L180), [witness_correct](Alias.lean#L211), [solve_correct](Alias.lean#L296), [synthesis](Alias.lean#L332), [impossible](Alias.lean#L341), [compiled_passes](Alias.lean#L358) | Typed rows and generated codes. Parsing, display and runtime remain outside the proofs. |
| §5, delegation | [Generic criterion](Alias.lean#L18) | Paper example. No end-to-end verification of a broker or grant log. |
| §§6–7, Theorem 3 | [maximum](Anchor.lean#L125), [unit_iff](Anchor.lean#L208), [single_iff](Anchor.lean#L339), [coupled_iff](Anchor.lean#L360), [from_subset_sum](Anchor.lean#L414) | Integer reduction, padding and attainability. Source hardness, NP membership, endpoint argument and bit complexity are paper arguments. |
| §8, dyadic proposition | [Finite checks](checks.py#L96) | Paper proof only. |
| §§9–10, Theorem 4 | [threshold](Sweep.lean#L92), [clipped](Sweep.lean#L136), [endpoints](Sweep.lean#L190), [exchange](Sweep.lean#L223), [repaired](Sweep.lean#L253), [exchangeBound](Sweep.lean#L288) | Natural-number identities and modeled exchanges. Rational extension and total runtime are paper arguments. The heap implementation is tested separately. |
| §§11–12, Theorem 5 | [neighbor](Replay.lean#L100), [connected](Replay.lean#L141), [upper_bound](Replay.lean#L205), [exact_certificate](Replay.lean#L290), [identical](Replay.lean#L306), [access_iff](Replay.lean#L312) | Witness sufficiency and necessity on a completion. The paper supplies finite counting and the adaptive transcript argument. |

## Reproduce and challenge

Run `make verify` with Make, Python 3.10+ and Lean 4.19.0. The script uses temporary copies to insert `#print axioms` inside each namespace. It treats warnings as errors and checks the dependency lists of all 82 named theorems against `propext`, `Quot.sound` and `Classical.choice`. Its source scan assumes the declaration layout used here. Inspect the statements and hypotheses when assessing the paper.

The three receipt examples test shared order, reversed order and uncertainty. The Python checks require 22,560 normalized decisions, 2,774 source instances per construction, 29,162 sweep cases and 34,749 replay transcripts. These finite comparisons can expose errors in the examples and algorithms. They cannot establish the general claims.

## Open questions

- Under partial drift, which restrictions on possible reports keep one bit sufficient? Try deleting one extra row at a time from [uncertain](Alias.lean#L375).
- When two records distinguish the same grants, how much does an additive selection objective overvalue keeping both?
- If a replay can return different answers on the same mask, which stability assumptions recover a useful bound? Include the initial transcript and distinguish a changed answer from a wrong one.
