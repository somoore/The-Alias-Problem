# Exact Query Complexity of Investigation Replay

*Shared evidence losses and reusable observations*

**Scott Moore** · Security researcher<br>
Version 0.1.3 · 23 December 2026<br>
Working paper awaiting peer review

[PDF](replay.pdf) · [LaTeX](replay.tex) · [Proof index](../RESEARCH.md#investigation-replay-proofs)

I replay the same incident with different records missing. I want the cheapest further loss that makes the answers disagree, using the same removal in every replay.

## Abstract

I count new calls needed to find the cheapest disagreement, or rule one out within budget. The observer is deterministic, with at least two possible labels and two distinct starting masks.

For arbitrary completions of the recorded answers, one fixed set of calls attains the exact worst-case bound. Even an adaptive strategy needs every call in that set on one completion.

**Keywords** · Query complexity, decision trees, counterfactuals, evidence loss

### Three unknown masks, one call

Let $`a,b,c`$ denote three evidence sources. A mask lists missing sources. Start at $`\{a\}`$ and $`\{b\}`$. Each additional loss costs one unit, and the budget is one.

The reachable masks are

```math
\begin{gathered}
\{a\},\quad\{b\},\\[4pt]
\{a,b\},\quad\{a,c\},\quad\{b,c\}.
\end{gathered}
```

Suppose $`\{a\}`$ returned Ash and $`\{a,b\}`$ returned Bea. Query only $`\{b\}`$. If its answer differs from Ash, the starts already disagree.

Otherwise remove $`b`$ from both versions. The first becomes $`\{a,b\}`$, the second remains $`\{b\}`$, and the answers disagree at cost one.

The two unknown masks involving $`c`$ can be skipped. Without reading $`\{b\}`$, both prices remain possible. The exact worst case is one call.

Stability says nothing about accuracy. A pipeline can name the same wrong agent every time.

## 01 · The comparison graph

For a fixed request, remove the specified records and rerun a join on session and request ID. Return the unique worker ID or abstain. A fresh model judgment that can change on identical inputs falls outside this analysis.

Freeze the incident, pipeline, configuration, clock and randomness. For a finite set $`D`$ of evidence domains let $`f:2^D\to\Sigma`$ be any deterministic answer after the indicated losses, with $`|\Sigma|\ge2`$. Abstention counts as an answer.

I count distinct new masks with a reply and exclude failed attempts. Assign positive integer prices and write $`c(Z)`$ for their sum over $`Z`$.

Given a nonnegative integer budget $`B`$ and at least two distinct starting masks among $`X_1,\ldots,X_k`$, find a cheapest $`Z`$ with $`c(Z)\le B`$ such that some $`f(X_i\cup Z)\ne f(X_j\cup Z)`$, or certify none exists.

Charge $`c(Z)`$ once for the shared intervention. Separately, count one observer call per new final mask $`T`$. A reply is reusable wherever $`T`$ recurs.

### Context and access price

Put $`U=\bigcup_i X_i`$. Define the context and access price

```math
\begin{gathered}
w(T)=T\setminus U, \\[4pt]
p(T)=\min_{i:X_i\subseteq T} c(T\setminus X_i)
\end{gathered}
```

with an empty minimum equal to infinity. At threshold $`t`$ take vertices $`p(T)\le t`$. Join two if a common intervention costing at most $`t`$ produces them from two starts.

### Lemma

Two reachable masks are connected exactly when their contexts agree. Every vertex has a distinct neighbor at its access price.

**Proof.** Every edge preserves context. Represent $`T=X_i\cup Z`$ with $`Z=T\setminus X_i`$ at minimum price. If $`d\in Z\cap U`$, choose $`X_j`$ containing $`d`$. The same $`Z`$ reaches $`R=X_j\cup Z`$, which can also be reached for at most $`c(Z)-c(\{d\})`$. Hence $`R\ne T`$.

Repeat with a cheapest representation of $`R`$. Strict descent ends at a root $`X_j\cup w(T)`$.

In each context all roots form a clique at cost $`c(w(T))`$, its lowest possible price. Distinct starts give distinct roots because the context is outside $`U`$. Thus every root has a neighbor too, and every step respected $`t`$. □

## 02 · The exact call count

Let $`V=\{T:p(T)\le B\}`$. Write $`S\subseteq V`$ for previously measured masks with consistent replies $`y_T`$.

### The cutoff from recorded replies

Let $`P`$ contain exactly the pairs $`(T,R)\in S\times S`$ with $`w(T)=w(R)`$ and $`y_T\ne y_R`$. The cutoff is

```math
H=\min_{(T,R)\in P}\max\{p(T),p(R)\}.
```

Take $`H=\infty`$ when the set of conflicts is empty. For finite $`H`$, take a pair attaining it. Its endpoints are connected by price $`H`$, so some edge must disagree by then.

The unmeasured masks strictly below the cutoff form the set

```math
Q=\{T\in V\setminus S:p(T)\lt H\}.
```

### Theorem 1

Among exact deterministic strategies, the minimum worst-case number of new calls is $`|Q|`$.

A strategy must return a cheapest intervention with two measured answers or certify agreement within budget.

### Lower bound

Keep every recorded reply. In each context give all unmeasured vertices the earliest measured reply by access price, breaking ties consistently. Use a default label if none was measured. Below $`H`$ every component is constant.

If $`H`$ is finite, the recorded conflict forces disagreement at $`H`$.

Run any exact strategy on this completion. If it skips some $`T\in Q`$, change only that reply to another label. All earlier answers are unchanged, so induction on the adaptive decisions gives the same transcript and output.

Yet a neighbor at price $`p(T)`$ retains the old label. No cheaper intervention reaches $`T`$. The first disagreement is now $`p(T)<H`$. This contradiction forces every call in $`Q`$ on the same run.

### Upper bound

Read $`Q`$. Every affordable comparison cheaper than $`H`$ is now known. Return a cheapest disagreement there if one exists.

If $`H=\infty`$ this exhausts the budget. Otherwise take a measured conflicting pair realizing $`H`$.

If its context costs $`H`$, both vertices are roots and that context directly witnesses disagreement. If it costs less, all cheaper vertices there agree by connectivity. A measured endpoint at $`H`$ must differ from that common label. Its strictly cheaper neighbor from the lemma supplies a measured witness. No extra call at $`H`$ is needed. □

### Why shared losses matter

On a three-vertex path with both edges priced one, different labels at the ends force disagreement. You still need the middle label to name the edge. Within each context, roots are adjacent and every other vertex has a cheaper neighbor.

If all starts coincide, zero calls suffice.

With two disjoint starts of size $`m\ge1`$ covering $`2m`$ domains, full budget and no history, the two families of supersets overlap only at the full mask. The bound is $`2^{m+1}-1`$, exponential in $`m`$.

## 03 · Witness recovery and limits

### Finding a witness

Enumerate affordable removals. Save a cheapest way to reach each mask and each pair. Group known masks by context and sort by access price. In each group, find the first reply that differs from its cheapest member’s reply. The lowest such price is $`H`$.

I query a mask of lowest access price in $`Q`$ and update $`H`$ and $`Q`$ after each reply. Since $`H`$ never rises, the original $`|Q|`$ is a worst-case bound. A lower cutoff saves exactly those pending calls at or above the new cutoff.

In the opening example, a reply other than Ash lowers $`H`$ to zero on the last call. With only $`\{a\}`$ recorded, that same reply at $`\{b\}`$ saves three of four calls.

When $`Q`$ is empty, return a cheapest shared removal with two measured, conflicting replies. If none exists, report agreement. Enumeration can take exponential time.

### Limits and earlier work

I can reuse a reply only if the final mask determines it. A changed prompt, clock, removal order or external service can invalidate the cache. The bound allows arbitrary deterministic completions.

Graph active learning [1] seeks a classification. Blanc et al. [2] find a nearest change for a monotone binary model.

I ask for one shared removal across several starting masks. The lower bound uses a standard decision-tree argument [3]. The extra requirement here is to return a pair of replies that I have actually measured.

### Verification

Run `make verify` at the [repository root](https://github.com/somoore/The-Alias-Problem). In `ReplayAdaptive.lean`, `additive_minimax` proves the exact number of distinct new calls, including adaptive choices. Lean uses $`B+1`$ for infinity. The proof counts calls. It gives no runtime bound.

I compared the formula with exhaustive search in 34,749 binary and 8,704 ternary synthetic cases with partial transcripts.

## Conclusion

Once the recorded answers force a disagreement by price $`H`$, no new call at that price is necessary. Below it, every unmeasured reachable mask can be necessary on the same run. With no reusable answers the count can still be exponential.

## References

**[1]** G. Dasarathy, R. Nowak and X. Zhu (2015). [S2: An efficient graph based active learning algorithm with application to nonparametric classification](https://proceedings.mlr.press/v40/Dasarathy15.html). PMLR 40, 503–522.

**[2]** G. Blanc et al. (2022). [A query-optimal algorithm for finding counterfactuals](https://proceedings.mlr.press/v162/blanc22a.html). PMLR 162, 2075–2090.

**[3]** H. Buhrman and R. de Wolf (2002). [Complexity measures and decision tree complexity: a survey](https://doi.org/10.1016/S0304-3975(01)00144-X). Theor. Comput. Sci. 288, 21–43.
