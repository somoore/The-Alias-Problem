# Reciprocal selection · priority and proof review

23 December 2026 · [Working paper](selection.md) · [Tests](../experiments/refute.py)

I found no earlier classification of these two exact problems in the sources below. That leaves priority unsettled. The results share one reduction. The coupled case adds a choice of $`x=y`$ at constant fixed cost.

## What counts as a match?

Check the [preprint, p. 12](https://arxiv.org/pdf/2511.01416#page=12) against the [journal article, §§2 and 5](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf#page=9). Both list W-Con-Car $`(p)`$ and $`(p,k)`$ with reciprocal weights as open.

Both decisions precede the attack. Any positive increase pays the full $`1/d_i`$ once, even if the increase is tiny. The budget inequality includes equality. The single family chooses $`p`$ items across disjoint modes. The coupled family chooses $`p`$ per mode and requires at least $`p-k`$ in common. A hardness result for a restriction of these rules would suffice. Hardness for a larger class alone would not.

| Source | Which step carries over? |
| --- | --- |
| [Lhomme et al., Observations 4–5](https://doi.org/10.1016/j.tcs.2026.116269) | Arbitrary support weights permit $`w_i=d_i`$. Reciprocal **volume** gives a unit charge at the full endpoint. Neither substitution establishes reciprocal **support** hardness. |
| [Goerigk and Khosravi, Theorem 1](https://doi.org/10.1007/s00291-024-00772-0) | Their partition proof uses budget $`V-1`$ and a cost cap $`V`$ to force equality. Survival is a constraint. Here the anchor puts the shortfall penalty inside the same worst-case cost with inverse charges and exact cardinality. |
| [Poss, knapsack uncertainty](https://doi.org/10.1016/j.disopt.2017.09.004) | A continuous knapsack polytope permits partial spending. The example on the first page of the draft distinguishes fractional activation, normalized volume and support charges. |
| [Brauner et al., alternatives](https://doi.org/10.1016/j.dam.2024.02.005) and [Chassein et al., recoverable selection](https://doi.org/10.1016/j.ejor.2017.08.013) | A post-scenario choice changes the order of decisions. A shared overlap parameter alone does not establish equivalence. |
| [Bertsimas and Sim](https://doi.org/10.1007/s10107-003-0396-4) and [Lee and Kwon](https://www.chkwon.net/papers/lee20144or.pdf) | For unit charges the threshold argument is established. The proposed improvement for single Any-Car $`(p)`$ maintains the best $`p`$ between thresholds and bounds strict swaps by $`n`$. |

## How I tried to break the arguments

- **Avoid the anchor.** Every original fits in the attack. Selecting only originals costs too much. With the anchor, dropping an original to hit it loses more than it gains. The exact cutoff is $`S=B-1`$.
- **Exploit the overlap.** The direct tests enumerate both vectors and all allowed $`k`$. In the proof the fixed costs are constant, so full overlap gives a feasible extension of every $`y`$. The proof says nothing about hardness caused by overlap itself.
- **Exploit precision.** The second proof puts every deviation within $`2^{-n}`$ of $`p`$. Its input precision grows. The tests check all small support boundaries and include integers beyond binary64 precision. Neither reduction proves strong NP-hardness.
- **Change the model.** In §7 a strict inequality or discrete normalized volume changes a no-instance to yes. Rounding just the deviations changes a yes-instance to no. These are deliberate failures under other rules.
- **Break the sweep.** Compare the recovered plan with a separate loss-ordered dynamic program, reverse item order, test ties and force $`n`$ strict swaps. This concerns unit charges only.

## Search scope

I searched indexed papers, arXiv, author manuscripts and [Lhomme’s publication list](https://lhommeant.github.io/) using the title, DOI, problem labels and combinations of the following terms.

- Weighted cardinality, reciprocal or normalized weights, budgeted uncertainty, robust single-stage selection.
- Knapsack uncertainty, budgeted interdiction, inverse profits, bilevel knapsack, robust matroid selection.
- Threshold enumeration, parametric selection, robust selection with alternatives, sorting and $`O(n\log n)`$.

The search did not cover all theses, proceedings, non-English publications or unindexed manuscripts. I could not establish a complete forward citation list. A priority claim would need further checking, especially for a reduction under another name or a general algorithm that already implies the sweep bound.
