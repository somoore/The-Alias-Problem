# Research contributions

[Paper](paper/paper.md) · [References](paper/paper.md#references) · [Experiments](experiments/checks.py) · [Additional checks](experiments/crosscheck.py)

## Where the argument differs from earlier work

**Receipts.** [Zero-error coding](https://doi.org/10.3390/e26040338) and [signed graph balance](https://doi.org/10.1307/mmj/1028989917) supply the mathematics. My example holds every candidate set fixed and varies which reports can follow a dispatch. It explains why counting names can give the wrong receipt size. The [delegation](https://arxiv.org/abs/2606.09692) and [origin](https://arxiv.org/abs/2612.35142) questions also differ. Two grants can authorize the same caller.

**Reciprocal weights.** [Lhomme et al., §5](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf#page=9) left W-Con-Car $(p)$ and W-Con-Car $(p,k)$ open. A larger deviation is both cheaper to activate and more damaging. Sorting by decreasing deviation gives an optimal attack on a fixed plan. The difficulty lies in choosing it. The anchor makes the worst cost jump just below the target subset sum. The second construction preserves hardness even with deviations within $2^{-n}$ of $p$, using increasing precision.

**Unit charges.** The [threshold identity](https://doi.org/10.1007/s10107-003-0396-4) is standard. The step I rely on is counting selected flat scores. Each exchange consumes one, and each item can replenish the count at most once. This gives $p+n$ exchanges and linear storage. The comparison with [Theorem 1](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf#page=5) concerns exact arithmetic operations for Any-Car $(p)$. The bound improves when $p^2/\log n$ tends to infinity.

**Replay.** [Graph active learning](https://proceedings.mlr.press/v40/Dasarathy15.html) also queries vertex labels. Here the goal is a cheapest disagreement under a shared intervention. The cutoff is the first price at which two measured masks in the same component disagree. Each non-root mask has a cheaper neighbor. Earlier replies can therefore certify the cutoff without querying every mask tied at that price. The lower bound forces all cheaper unknown masks on one completion.

These are proposed results. The comparisons above do not establish priority.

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

## Verification limits

`make verify` checks 82 proofs against their [v0.1.0 types](proofs/v0.1.0-types.json) using current definitions. Changes to definitions still need review. I exported the types with `#check @name` on Lean 4.19.0 using explicit arguments and full names, then normalized private prefixes and unused binders.

The verifier rejects warnings and axioms outside `propext`, `Quot.sound` and `Classical.choice`. Lean 4.37.1 reports `Classical.choice` for 28 additional declarations. Both versions use all three axioms.

## Open questions

- Under partial drift, which restrictions on possible reports keep one bit sufficient? Try deleting one extra row at a time from [uncertain](proofs/Alias.lean#L375).
- When two records distinguish the same grants, how much does an additive selection objective overvalue keeping both?
- If a replay can return different answers on the same mask, which stability assumptions recover a useful bound? Include the initial transcript and distinguish a changed answer from a wrong one.
