# Reciprocal selection and earlier work

23 December 2026 · [Working paper](selection.md) · [Tests](../experiments/refute.py) · [Proof index](../RESEARCH.md)

I found no earlier classification for these exact reciprocal charges. Priority is still open. The two families share a reduction. Constant fixed costs make full overlap possible in the coupled case.

## Comparison with the published model

Lhomme et al. give the [model on page 3](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf#page=3) and list the reciprocal cases as open on [page 9](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf#page=9). See also [the preprint, page 12](https://arxiv.org/pdf/2511.01416#page=12). Here is how I read their definitions.

| Published condition | What to check in Lean |
| --- | --- |
| Choose both vectors before costs change. Real perturbations are allowed. | In [decision](../proofs/Fractions.lean#L148), the two masks come before the universal quantifier over perturbations. The adversary can change any row. Only the uncertain mask adds a loss. |
| Single and coupled decisions | The single masks are disjoint and select $`p`$ in total. Both coupled masks have size $`p`$ and share at least $`p-k`$ items. A shared item incurs both costs. |
| Weighted cardinality | Every positive increase pays $`1/d_i`$ once, even a partial one. Equality with the budget is allowed. The general model admits zero deviations. The [reciprocal input](../proofs/Fractions.lean#L37) requires $`d_i>0`$ so the charge exists. |
| Parameter range | Section 2 calls the parameters positive and also displays zero endpoints. The reductions use [positive selection size](../proofs/Completeness.lean#L46) and [fixed k = 1](../proofs/Completeness.lean#L73) for the coupled case. The single encoding ignores the overlap constraint and sets the unused field to zero in the reduction. |
| Minimize worst cost | I ask if the minimum is at most a binary rational threshold. Lean checks [attainment](../proofs/Optimum.lean#L46) and [equivalence](../proofs/Optimum.lean#L88). The decisions are NP-complete. An exact optimizer would decide them, so optimization is NP-hard. |

## Earlier results

For arbitrary weights, Observation 4 of the preprint reports $`\Sigma_2^p`$-hardness for the single family and NP-hardness for the coupled family. The journal reports $`\Sigma_2^p`$-hardness for both, even with $`c_i\in\{0,c\}`$. With reciprocal charges, a sorted prefix suffices to check either plan. I prove NP-completeness of the two threshold problems without imposing that restriction on $`c_i`$.

| Source | Relation to this paper |
| --- | --- |
| [Lhomme et al., Observations 4–5](https://doi.org/10.1016/j.tcs.2026.116269) | Arbitrary support weights permit $`w_i=d_i`$. Reciprocal **volume** gives a unit charge at the full endpoint. Neither substitution establishes reciprocal **support** hardness. |
| [Goerigk and Khosravi, Theorem 1](https://doi.org/10.1007/s00291-024-00772-0) | Their partition proof uses budget $`V-1`$ and a cost cap $`V`$ to force equality. Survival is a constraint. Here the anchor puts the shortfall penalty inside the same worst-case cost with inverse charges and exact cardinality. |
| [Poss, knapsack uncertainty](https://doi.org/10.1016/j.disopt.2017.09.004) | A continuous knapsack polytope permits partial spending. The example on the first page of the draft distinguishes fractional activation, normalized volume and support charges. |
| [Brauner et al., alternatives](https://doi.org/10.1016/j.dam.2024.02.005) and [Chassein et al., recoverable selection](https://doi.org/10.1016/j.ejor.2017.08.013) | A post-scenario choice changes the order of decisions. A shared overlap parameter alone does not establish equivalence. |
| [Bertsimas and Sim](https://doi.org/10.1007/s10107-003-0396-4) and [Lee and Kwon](https://doi.org/10.1007/s10288-014-0270-7) | For unit charges the threshold argument is established. The proposed improvement for single Any-Car $`(p)`$ maintains the best $`p`$ between thresholds and bounds strict swaps by $`n`$. |
| [Goerigk, Henke and Wulf](https://arxiv.org/pdf/2602.16465#page=4) | They cite the single-stage formulation, then classify two-stage models. The second choice can depend on the realized costs. |
| [Shao](https://arxiv.org/abs/2608.08861) | Reuses calculations across thresholds for multiple-choice knapsack relaxations. I maintain an exact top-$`p`$ set for unit-charge selection. |

For single Any-Car $`(p)`$, [Theorem 1 in the preprint](https://arxiv.org/pdf/2511.01416#page=6) states $`O(np^2)`$. Including sorting and a quadratic alternative, the [journal theorem](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf#page=5) gives $`O(\min\{np^2+n\log n,n^2\})`$. My sweep uses $`O(n\log n)`$ operations under the unit-cost assumptions of Section 7. It improves the order of the journal bound when $`p^2/\log n`$ tends to infinity. For fixed $`p`$ the journal bound and mine agree in order.

Theorem 8 of [Goerigk and Lendl](https://doi.org/10.5802/ojmo.5) gives a related selection algorithm. Its two-sort special case uses a regional volume budget and a single mode per item. Here each item has a fixed and an uncertain mode, and the budget counts positive increases.

## Counterexamples and checks

- **Avoid the anchor.** Every original fits in the attack. Selecting only originals costs too much. With the anchor, dropping an original to hit it loses more than it gains. The exact cutoff is $`S=B-1`$.
- **Exploit the overlap.** The direct tests enumerate both vectors and all allowed $`k`$. In the proof the fixed costs are constant, so full overlap gives a feasible extension of every $`y`$. The proof says nothing about hardness caused by overlap itself.
- **Exploit precision.** The second proof puts every deviation within $`2^{-n}`$ of $`p`$. Its input precision grows. The tests check all small support boundaries and include integers beyond binary64 precision. Neither reduction proves strong NP-hardness.
- **Change the model.** In §7 a strict inequality or discrete normalized volume changes a no-instance to yes. Rounding just the deviations changes a yes-instance to no. These are deliberate failures under other rules.
- **Break the sweep.** Compare the recovered plan with a separate loss-ordered dynamic program, reverse item order, test ties and force $`n`$ strict swaps. The [full solution](../experiments/checks.py#L232) also returns a worst perturbation. A constant score such as $`(s,f,g)=(3,2,1)`$ gives the formal scan two redundant endpoints. Python skips them. The comparison is on optimal costs and feasible witnesses, so different ties and event lists are allowed.

## Search scope

I searched indexed papers, arXiv, author manuscripts and [Lhomme’s publication list](https://lhommeant.github.io/) using the title, DOI, problem labels and combinations of the following terms.

- Weighted cardinality, reciprocal or normalized weights, budgeted uncertainty, robust single-stage selection.
- Knapsack uncertainty, budgeted interdiction, inverse profits, bilevel knapsack, robust matroid selection.
- Threshold enumeration, parametric selection, robust selection with alternatives, sorting and $`O(n\log n)`$.

I checked the [OpenAlex citation list](https://api.openalex.org/works?filter=cites:W7214340777&select=id,title,doi) and [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2511.01416?fields=title,citationCount,citations.title). Both returned the two-stage paper above. I also screened citing titles for the closest reductions and threshold algorithms.

Indexes can lag, separate versions or miss work. I could have missed a thesis, a paper using other terminology or a more general algorithm. The search does not establish priority.
