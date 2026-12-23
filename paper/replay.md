# Exact Query Complexity of Investigation Replay

## Shared evidence losses and reusable observations

Scott Moore · Working paper 0.1.0 · 23 December 2026

[PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/replay.pdf) · [LaTeX](replay.tex) · [Proof index](../RESEARCH.md)

Two copies of the same incident are missing different records. Which additional records could we drop from both copies at the lowest cost to make the answers disagree? Some versions of the incident have already been evaluated. Which results can the reviewer reuse?

**Abstract**  I give the minimum worst-case number of additional calls to a deterministic observer, conditional on a consistent partial transcript. One cutoff suffices. Query the unobserved affordable masks with access price strictly below the first recorded conflict. The same set works for every completion, and one completion forces every call in the set.

### Three unknown masks, one call

Let $`a,b,c`$ denote three evidence sources. A mask lists missing sources. Start at $`\{a\}`$ and $`\{b\}`$. Each additional loss costs one unit, and the budget is one. The reachable masks are

```math
\{a\},\quad\{b\},\quad\{a,b\},\quad\{a,c\},\quad\{b,c\}.
```

Suppose $`\{a\}`$ returned Ash and $`\{a,b\}`$ returned Bea. Query only $`\{b\}`$. If its answer differs from Ash, the starts already disagree. Otherwise remove $`b`$ from both versions. The first becomes $`\{a,b\}`$, the second remains $`\{b\}`$, and the answers disagree at cost one.

The two unknown masks involving $`c`$ can be skipped. Without reading $`\{b\}`$, both prices remain possible. The exact worst case is one call.

The task is to detect disagreement. A pipeline that always names the same wrong agent is perfectly stable under replay.

## 01 · The comparison graph

Freeze the incident, pipeline, configuration, clock and randomness. For a finite set $`D`$ of evidence domains let $`f:2^D\to\Sigma`$ be any deterministic answer after the indicated losses, with $`|\Sigma|\ge2`$. Abstention is an answer. Each counted query returns its label. Failed attempts fall outside the bound. Assign positive integer prices and write $`c(Z)`$ for their sum over $`Z`$.

Given a nonnegative integer budget $`B`$ and at least two distinct starting masks among $`X_1,\ldots,X_k`$, find a cheapest $`Z`$ with $`c(Z)\le B`$ such that some $`f(X_i\cup Z)\ne f(X_j\cup Z)`$, or certify none exists. Charge $`c(Z)`$ once for the shared intervention. Separately, count one observer call per new final mask $`T`$. A reply is reusable wherever $`T`$ recurs.

**Geometry**  Put $`U=\bigcup_i X_i`$. Define the context and access price

```math
\begin{gathered}
w(T)=T\setminus U, \\
p(T)=\min_{i:X_i\subseteq T} c(T\setminus X_i)
\end{gathered}
```

with an empty minimum equal to infinity. At threshold $`t`$ take vertices $`p(T)\le t`$. Join two if a common intervention costing at most $`t`$ produces them from two starts.

**Lemma**  Components are exactly the classes of equal context. Every vertex has a distinct neighbor at its access price.

**Proof**  Every edge preserves context. Represent $`T=X_i\cup Z`$ with $`Z=T\setminus X_i`$ at minimum price. If $`d\in Z\cap U`$, choose $`X_j`$ containing $`d`$. The same $`Z`$ reaches $`R=X_j\cup Z`$, which can also be reached for at most $`c(Z)-c(\{d\})`$. Hence $`R\ne T`$. Repeat with a cheapest representation of $`R`$. Strict descent ends at a root $`X_j\cup w(T)`$.

In each context all roots form a clique at cost $`c(w(T))`$, its lowest possible price. Distinct starts give distinct roots because the context is outside $`U`$. Thus every root has a neighbor too, and every step respected $`t`$. □

## 02 · The exact call count

Let $`V=\{T:p(T)\le B\}`$. Write $`S\subseteq V`$ for previously measured masks with consistent replies $`y_T`$. Define

```math
\begin{gathered}
H=\min_{\substack{T,R\in S,\ w(T)=w(R)\\y_T\ne y_R}}\max\{p(T),p(R)\}, \\
Q=\{T\in V\setminus S:H>p(T)\}.
\end{gathered}
```

Take $`H=\infty`$ when the set of conflicts is empty. For finite $`H`$, take a pair attaining it. Its endpoints are connected by price $`H`$, so some edge must disagree by then.

**Theorem 1**  Among exact deterministic strategies, the minimum worst-case number of new calls is $`|Q|`$. A strategy must return a cheapest intervention with two measured answers or certify agreement within budget.

**Lower bound**  Keep every recorded reply. In each context give all unmeasured vertices the earliest measured reply by access price, breaking ties consistently. Use a default label if none was measured. Below $`H`$ every component is constant. If $`H`$ is finite, the recorded conflict forces disagreement at $`H`$.

Run any exact strategy on this completion. If it skips some $`T\in Q`$, change only that reply to another label. All earlier answers are unchanged, so induction on the adaptive decisions gives the same transcript and output. Yet a neighbor at price $`p(T)`$ retains the old label. No cheaper intervention reaches $`T`$. The first disagreement is now $`p(T)<H`$. This contradiction forces every call in $`Q`$ on the same run.

**Upper bound**  Read $`Q`$. Every affordable comparison cheaper than $`H`$ is now known. Return a cheapest disagreement there if one exists. If $`H=\infty`$ this exhausts the budget. Otherwise take a measured conflicting pair realizing $`H`$.

If its context costs $`H`$, both vertices are roots and that context directly witnesses disagreement. If it costs less, all cheaper vertices there agree by connectivity. A measured endpoint at $`H`$ must differ from that common label. Its strictly cheaper neighbor from the lemma supplies a measured witness. No extra call at $`H`$ is needed. □

Identical starts need zero calls. With two disjoint starts of size $`m\ge1`$ covering $`2m`$ domains, full budget and no history, the two families of supersets overlap only at the full mask. The bound is $`2^{m+1}-1`$, exponential in $`m`$.

## 03 · Using the bound

### From a transcript to a witness

Enumerate affordable interventions and cache each resulting mask once. Keep the cheapest way to reach each mask and one cheapest producing intervention for each pair of endpoints. Group measured masks by context. In each group scan them by increasing access price. The first answer different from the first label gives that group’s conflict price. Minimize over groups to get $`H`$.

After reading $`Q`$, inspect the recorded pairs whose two labels are known. Return a cheapest disagreeing pair with its stored intervention, or report agreement. Section 2 proves that the cheapest price is correct even if endpoints at the cutoff remain unread. Enumeration may itself take exponential time.

### What must remain fixed

Reusing a label assumes the same mask always gives the same answer, regardless of how the loss occurred. A changed prompt, external service or timing dependency can break that assumption. If order matters, the mask alone is an inadequate state description. No claim is made for stochastic replies or a model with promised correlations between labels.

Graph active learning such as $`S^2`$ [1] asks for vertex labels to learn a classification. This problem asks for a minimum-price disagreement with measured endpoints, under arbitrary deterministic completions. The shared-loss operation supplies the component structure. Priority for the exact bound has not been established.

### What was checked

Run `make verify` from the [repository](https://github.com/somoore/The-Alias-Problem). In `Replay.lean`, `upper_bound` gives witness sufficiency and `exact_certificate` establishes necessity on a common completion. Lean assumes strict increase under proper inclusion and uses $`B+1`$ for infinity. Counting and the adaptive argument are on paper.

The binary tests cover 34,749 partial transcripts. A separate oracle intersects valid outputs over completions for 8,704 ternary transcripts, allowing an optimal next query after each answer.

### References

[1] G. Dasarathy, R. Nowak and X. Zhu (2015). [S2: An efficient graph based active learning algorithm with application to nonparametric classification](https://proceedings.mlr.press/v40/Dasarathy15.html). PMLR 40, 503–522.

Synthetic examples. AI assisted with writing, code and proofs. This draft has not been independently peer reviewed.
