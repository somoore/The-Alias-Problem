# Research contributions

[Paper](paper/paper.md) · [References](paper/paper.md#references) · [Experiments](experiments/checks.py)

## What I think is new

Say I’m looking at a report that lists Ash and Bea. A receipt says the first agent made the call. If the broker saw Ash and Bea in that order, I have my answer. If it saw Bea and Cy and the list changed later, that same receipt can point to Bea.

That’s why I care about the order of events. I can have the full list of possible callers for every report and still get the logging requirement wrong.

I’ve tried to separate the results I’m proposing from the work they build on. I’d be interested in earlier proofs under the same assumptions, especially for the two selection problems in §6.

| Established work | What I used it for |
| --- | --- |
| [Witsenhausen](https://ieeexplore.ieee.org/document/1055607/) connects zero-error coding to graph coloring. [Charpenay et al.](https://doi.org/10.3390/e26040338) study side information design. | Hold each report’s candidate set fixed and vary what the issuer can see. The minimum alphabet changes from 2 to n under unrestricted drift. The coloring criterion is established mathematics. |
| [Harary](https://doi.org/10.1307/mmj/1028989917) gives the signed graph balance framework. | Apply parity constraints to roster order. For finite rows with wildcard fields, the solver constructs a bit assignment or establishes impossibility. |
| The [delegation](https://arxiv.org/abs/2606.09692) and [origin](https://arxiv.org/abs/2612.35142) papers motivate separate attribution targets. | Ask whether the same receipt separates conflicting grants as well as conflicting callers. Section 5 gives a counterexample to inferring the grant from the caller alone. |
| [Lhomme et al., §5](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf) leave two continuous cardinality cases open for reciprocal weights. | I use the same reduction to argue that both decision problems are NP-complete. Any positive increase pays the full reciprocal charge. The argument does not cover proportional charging or establish general hardness of attribution. |
| [Bertsimas and Sim](https://doi.org/10.1007/s10107-003-0396-4) provide the budgeted uncertainty background. | For single selection with unit charges, maintain the best p items through threshold changes. The proposed running time counts exact comparisons and arithmetic operations. |
| The replay argument uses connected components and indistinguishable completions. | With frozen deterministic replies and reusable masks, a cutoff from the existing transcript gives an exact worst-case count of additional calls. Computing the masks can still take exponential work. |

## Theorem-to-proof index

Links point to Lean declarations in this revision. Each row states the boundary of the check.

| Paper | Formal entry points | Scope |
| --- | --- | --- |
| §1, Theorem 1 | [same_candidates](proofs/Alias.lean#L89), [slot_works](proofs/Alias.lean#L54), [no_constant](proofs/Alias.lean#L122), [alias_gap](proofs/Alias.lean#L103), [stable_iff](proofs/Alias.lean#L62) | Candidate equality, sufficiency and separation. The bit counts follow by finite counting. |
| §2, obstruction | [triangle](proofs/Alias.lean#L128), [exact_candidates](proofs/Alias.lean#L394), [uncertain_impossible](proofs/Alias.lean#L430) | Three-way obstruction and concrete uncertain roster. |
| §3, Theorem 2 | [coloring](proofs/Alias.lean#L18), [orientations](proofs/Alias.lean#L30) | Conflicting histories and the orientation condition. |
| §4, solver | [overlap_iff](proofs/Alias.lean#L180), [witness_correct](proofs/Alias.lean#L211), [solve_correct](proofs/Alias.lean#L296), [synthesis](proofs/Alias.lean#L332), [impossible](proofs/Alias.lean#L341), [compiled_passes](proofs/Alias.lean#L358) | Typed rows and generated codes. Parsing, display and runtime remain outside the proofs. |
| §5, delegation | [Generic criterion](proofs/Alias.lean#L18) | Paper example. No end-to-end verification of a broker or grant log. |
| §§6–7, Theorem 3 | [maximum](proofs/Anchor.lean#L125), [unit_iff](proofs/Anchor.lean#L208), [single_iff](proofs/Anchor.lean#L339), [coupled_iff](proofs/Anchor.lean#L360), [from_subset_sum](proofs/Anchor.lean#L414) | Integer reduction, padding and attainability. Source hardness, NP membership, endpoint argument and bit complexity are paper arguments. |
| §8, dyadic proposition | [Finite checks](experiments/checks.py#L96) | Paper proof only. |
| §§9–10, Theorem 4 | [threshold](proofs/Sweep.lean#L92), [clipped](proofs/Sweep.lean#L136), [endpoints](proofs/Sweep.lean#L190), [exchange](proofs/Sweep.lean#L223), [repaired](proofs/Sweep.lean#L253), [exchangeBound](proofs/Sweep.lean#L288) | Natural-number identities and modeled exchanges. Rational extension and total runtime are paper arguments. The heap implementation is tested separately. |
| §§11–12, Theorem 5 | [neighbor](proofs/Replay.lean#L100), [connected](proofs/Replay.lean#L141), [upper_bound](proofs/Replay.lean#L205), [exact_certificate](proofs/Replay.lean#L290), [identical](proofs/Replay.lean#L306), [access_iff](proofs/Replay.lean#L312) | Witness sufficiency and necessity on a completion. The paper supplies finite counting and the adaptive transcript argument. |

## What I checked

Run `make verify` with Lean 4.37.1, Make and Python 3.10+. I kept the [original release](https://github.com/somoore/The-Alias-Problem/tree/v0.1.0) available so you can compare the two versions.

The verifier compiles temporary copies with warnings treated as errors. It asks Lean for the axioms behind each theorem and fails on dependencies outside `propext`, `Quot.sound` and `Classical.choice`. Lean 4.37.1 reports a dependency on `Classical.choice` for 28 more theorems than 4.19.0 did. Both versions already use all three axioms.

I also wanted to catch a proof that compiles because someone made its statement easier. For each of the 82 theorems, the verifier asks Lean to use the new proof at the [old type](proofs/v0.1.0-types.json). I recorded those types with `#check @name` on 4.19.0, using full names, explicit arguments, typed lambda binders and field notation turned off. I removed private module prefixes and replaced unused lambda names with underscores. The test uses the current definitions, so a reviewer still needs to check changes to the underlying model.

The three receipt examples test shared order, reversed order and uncertainty. The Python checks require 22,560 normalized decisions, 2,774 source instances per construction, 29,162 sweep cases and 34,749 replay transcripts. These finite comparisons can expose errors in the examples and algorithms. They cannot establish the general claims.

## Open questions

- Under partial drift, which restrictions on possible reports keep one bit sufficient? Try deleting one extra row at a time from [uncertain](proofs/Alias.lean#L375).
- When two records distinguish the same grants, how much does an additive selection objective overvalue keeping both?
- If a replay can return different answers on the same mask, which stability assumptions recover a useful bound? Include the initial transcript and distinguish a changed answer from a wrong one.
