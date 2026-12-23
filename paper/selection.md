# Robust Selection Under Reciprocal Cardinality Budgets

## Two decision problems and a unit-charge algorithm

**Scott Moore** · Security researcher  
Working paper 0.1.2 · 23 December 2026 · Awaiting peer review

[PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/selection.pdf) · [LaTeX](selection.tex) · [Proof index](../RESEARCH.md)

**Abstract**  I study two robust selection problems. Before costs increase, select $`p`$ items in either of two modes, or select $`p`$ per mode with a minimum overlap. Any positive increase on item $`i`$ costs the adversary $`1/d_i`$, where $`d_i>0`$ is the largest allowed increase. Sorting suffices to check a plan. Deciding whether some plan meets a cost limit is NP-complete in both models, even at budget one. The result persists for nearly equal dyadic deviations. When each increase costs one unit instead, I solve the first problem in $`O(n\log n)`$ comparisons and exact arithmetic operations.

**Keywords**  Robust selection, budgeted uncertainty, NP-completeness, sweep algorithms

### Reciprocal charges

Lhomme et al. [1, Section 5] left the complexity of two reciprocal cases open. A larger deviation costs less to activate and does more damage. This gives a greedy rule for attacking a fixed plan.

I encode a SUBSET SUM instance by adding one item, the anchor. A sum below the target leaves enough budget to hit the anchor too. A sum above the target already costs too much. Only equality passes. The second construction needs no anchor.

### Three budgets that give different answers

For a selected item with $`d=4`$ and $`\Gamma=1/8`$, a support charge of $`1/4`$ blocks every positive increase. A normalized volume budget $`\delta/4\le\Gamma`$ allows loss $`1/2`$. Relaxing a binary activation to $`0\le z\le1`$ with $`z/4\le\Gamma`$ and $`\delta\le4z`$ allows loss $`2`$.

Lean checks the classifications and the mathematical sweep. I give the heap and runtime argument in Section 5. Section 6 compares the results with earlier work. Priority remains open.

## 01 · Decision problems

Let $`C,c,d`$ be nonnegative rational vectors of length $`n\ge1`$, with $`d_i>0`$. Fix a positive rational budget $`\Gamma`$ and rational threshold $`T`$. Encode all numbers in binary. Choose $`x,y\in\{0,1\}^n`$ before the adversary moves. Does some feasible plan have cost at most $`T`$?

```math
F(x,y)=C^\top x+c^\top y+\max_{\delta\in\mathcal U}\delta^\top y,
```

```math
\mathcal U=\left\{0\le\delta\le d:\sum_{i:\delta_i>0}\frac1{d_i}\le\Gamma\right\}.
```

Here $`\delta`$ is real and $`0\le k\le p\le n`$ are integers. I use the feasible sets in [1, Section 2]. The reciprocal rule needs positive $`d_i`$.

**Single**  W-Con-Car $`(p)`$ selects $`p`$ distinct items, each in one mode. Require $`\sum_i(x_i+y_i)=p`$ and $`x^\top y=0`$.

**Coupled**  W-Con-Car $`(p,k)`$ requires $`\sum_i x_i=\sum_i y_i=p`$ and $`x^\top y\ge p-k`$. Both costs apply on the overlap.

**Theorem 1**  With $`p`$ part of the input, both threshold problems are NP-complete even at $`\Gamma=1`$. The construction works for every allowed overlap bound, including fixed $`k=1`$ in the coupled case.

The source asks for the minimum of $`F`$. There are finitely many plans, and the maximum below is attained. Thus a yes answer means exactly $`\min F\le T`$. Computing that minimum is NP-hard. The classification as NP-complete applies to the decision question.

### Membership in NP

For a certificate $`(x,y)`$, check feasibility and discard increases outside $`y`$. For each affordable set, allow increases only on that set, including zero. These closed boxes form a finite union on which the maximum exists. Increasing every active coordinate to its endpoint preserves its support charge.

Order the selected deviations from largest to smallest. Among all supports of a given size the prefix has both minimum charge and maximum loss. Hence the longest affordable prefix is optimal, including ties. Use exact rational comparisons. Products of denominators have bit length bounded by the sum of their bit lengths, so the check is polynomial.

## 02 · The anchor reduction

**Source**  Ask if exactly $`q`$ of some positive integers $`v_i`$ sum to $`B\ge1`$. From SUBSET SUM [2] with $`m\ge1`$ nonnegative integers $`a_i`$ and positive target $`b`$, take all $`a_i+1`$, append $`m`$ ones, and put $`q=m`$, $`B=b+m`$. Pad a solution with ones. Conversely subtract one per selected entry to recover a subset summing to $`b`$. For target zero use a fixed yes-instance. An empty list with positive target is a no-instance.

**Construction**  Use one additional item, the anchor. Set

```math
\begin{gathered}
W=1+\sum_i v_i,\quad D=W(B+1), \\
\Gamma=\frac{W+B-1}{D}, \\
p=q+1,\quad T=qD+B.
\end{gathered}
```

For each original item take $`d_i=D/v_i`$ and $`c_i=D+v_i-d_i\ge0`$. Set $`d_\star=D/W=B+1`$ and $`c_\star=0`$.

In the single family set every $`C_i=T+1`$. A qualifying plan can use only uncertain choices. In the coupled family set every $`C_i=0`$. Take $`x=y`$ for any size-$`p`$ choice of $`y`$. This costs nothing extra and gives full overlap, even for $`k=0`$.

### Why the anchor detects equality

All original increases fit together since they cost $`(W-1)/D`$. Choosing $`q+1`$ originals without the anchor therefore costs at least $`(q+1)D>T`$ in the worst case.

With the anchor, let $`S`$ be the sum of the $`q`$ selected original values. All selected increases fit exactly when $`S+W\le W+B-1`$, or $`S<B`$. Otherwise an attack including the anchor must forgo a larger deviation, since $`v_i<W`$ for every original. The adversary then takes every selected original and skips the anchor. The exact worst cost is

```math
qD+S+(B+1)\mathbf{1}_{\{B>S\}}.
```

It is at most $`T`$ precisely for $`S=B`$. Equality in the support constraint at $`S=B-1`$ matters.

**Normalize**  Multiply all $`C,c,d,T`$ by the constructed positive $`\Gamma`$. All reciprocal charges divide by $`\Gamma`$, so budget one permits exactly the same supports. Costs and threshold scale together. Each displayed fraction uses $`O(\log W+\log(B+1)+\log(p+1))`$ bits. Together with membership this proves Theorem 1. □

Example before scaling. For $`(v_1,v_2,v_3)=(1,2,3)`$, $`q=2`$ and $`B=4`$, we get $`D=35`$ and $`T=74`$. With the anchor, sums $`3,4,5`$ cost $`78,74,75`$. Only the middle sum passes. This reduction does not show strong NP-hardness.

## 03 · Nearly equal deviations

**Proposition**  Both decisions remain NP-complete with $`\Gamma=1`$, $`C_i=p+1`$ and positive dyadic data satisfying $`|c_i-1|<2^{-n}`$ and $`|d_i-p|<2^{-n}`$. The derived reciprocal charges can be general rationals.

**Proof**  Use the padded source with $`n=2p`$, $`p=q\ge1`$ and $`1\le B\le\sum_i v_i`$. Before padding, replace target zero by the yes-instance $`((2),2)`$ and targets above the total by the no-instance $`((2),1)`$. There is no anchor. Take the smallest powers of two $`W>\sum v_i`$ and $`N\ge p`$. Define

```math
\begin{gathered}
U=2^n W,\quad A=8NWU, \\
h_i=(B-1/2-pv_i)/A,
\end{gathered}
```

```math
\begin{gathered}
d_i=p+h_i, \\
c_i=1+v_i/U-h_i, \\
T=p^2+(B+1/2)/U.
\end{gathered}
```

We have $`|h_i|<pW/A\le1/(8U)`$. Since $`v_i\le W-1`$, both proximity bounds follow. Individual denominator bit lengths are $`O(n+\log W)`$. For $`p>1`$, any $`p-1`$ charges sum to less than one since $`d_i>p-1`$. For $`p=1`$ the empty support fits.

For $`p`$ uncertain choices summing to $`S`$ in the source, expand the reciprocal charges over those choices exactly.

```math
\begin{gathered}
\sum_i\frac1{p+h_i}=1+\frac{S-B+1/2}{pA}+R, \\
R=\sum_i\frac{h_i^2}{p^2(p+h_i)}.
\end{gathered}
```

Indeed $`1/(p+h)=1/p-h/p^2+h^2/(p^2(p+h))`$. Since $`d_i>p/2`$ and $`A\ge8pW^2`$, we obtain $`0\le R<2W^2/A^2\le 1/(4pA)`$. Thus $`S\le B-1`$ gives charge below one by at least $`1/(4pA)`$, while $`S\ge B`$ gives charge above one by at least $`1/(2pA)`$.

With a fixed choice in the single family, at most $`p-1`$ uncertain choices remain. They can all be hit. Each fully increased item costs $`p+1+v_i/U`$, so the total is at least $`p(p+1)>T`$. With all choices uncertain and $`S<B`$ the same bound holds. For $`S\ge B`$, the adversary omits one smallest deviation. The worst cost is

```math
p^2+S/U-\min_{i:y_i=1} h_i .
```

Its distance from $`p^2+S/U`$ is less than $`1/(8U)`$, so precisely $`S=B`$ passes. In the coupled family add $`p(p+1)`$ to $`T`$ for the fixed choices and use $`x=y`$ to extend every $`y`$. □

The dyadic restriction applies to costs, deviations and threshold. Precision grows with the input. Rounding all $`d_i`$ to $`p`$ makes every size-$`p`$ support fit.

## 04 · Unit charges

Now charge one unit per positive increase in the single family. Put $`a=\lfloor\Gamma\rfloor`$. The adversary can fully increase up to $`a`$ uncertain items. This covers continuous cardinality and the discrete endpoint model for $`d_i>0`$. Charging a zero deviation just because $`\delta_i=d_i=0`$ would consume budget.

**Theorem 2**  For this version of Any-Car $`(p)`$, one can return an optimal plan in $`O(n\log n)`$ comparisons and arithmetic operations with $`O(n)`$ extra space. The bound assumes exact ordered arithmetic.

### From cost to score

Choose $`H\ge\max_i\{C_i,c_i+d_i\}`$. Set $`s_i=H-C_i`$, $`f_i=H-c_i`$, $`g_i=H-c_i-d_i`$. An item's fixed score is $`s_i`$. Its uncertain score falls from $`f_i`$ to $`g_i`$. For every attack the score plus cost is $`pH`$, so optimal worst cost equals $`pH-V_p`$, where $`V_p`$ is the maximum guaranteed score.

Write $`L_j`$ for the sum of the $`j`$ largest entries, padding nonnegative lists with zeros. For the losses $`d`$ on the selected uncertain items, the threshold argument in robust optimization [3] gives

```math
\begin{gathered}
L_a(d)=\min_{t\ge0}\left(at+\sum_i(d_i-t)_+\right), \\
r_+=\max(0,r).
\end{gathered}
```

Each selected loss contributes at most $`t`$ plus its excess. At the $`a`$th largest loss the larger entries and cutoff ties give equality. Use zero if all fit and the maximum loss or zero on an empty list if $`a=0`$.

**Proof of Theorem 2**  Subtract this minimum from the unattacked score. Maximization over plans and over $`t`$ commute. At fixed $`t`$ the uncertain contribution is $`f_i-(d_i-t)_+=\min(f_i,g_i+t)`$. Choose a mode independently per item, then retain the best $`p`$.

```math
\begin{gathered}
w_i(t)=\max\{s_i,\min(f_i,g_i+t)\}, \\
V_p=\max_{t\ge0}\{L_p(w(t))-at\}.
\end{gathered}
```

With $`h_i=\max(s_i,g_i)`$ the score is constant if $`f_i\le h_i`$. Otherwise it rises at slope one from time $`h_i-g_i`$ to $`f_i-g_i`$ and is flat before and after. Between consecutive switches the objective is a maximum of affine subset sums minus $`at`$, hence convex. Zero and the switch times suffice, since the final tail cannot increase.

## 05 · Maintaining the best items

### Sweep in increasing time

For $`p=0`$ return the empty plan. Start with the top $`p`$ scores at zero, all flat. Use a min-heap for selected flat scores and a max-heap for rejected rising scores keyed by $`g_i`$. Each score has a base and slope. If selected bases sum to $`S`$ and $`r`$ selected scores rise, evaluate $`S+(r-a)t`$ in constant time.

At each event $`t`$, including zero, use the incoming slopes. Swap the highest rejected rise with the lowest selected flat while both exist and the rise strictly beats the flat. Then apply all slope changes at $`t`$. They preserve values. Update the heaps and totals after each change. Save a maximizing time.

### Invariant and total work

Every selected item was at least as good as every outsider at the last endpoint. Equal slopes preserve order. Only a rejected rise can pass a selected flat.

The incoming rise beats the weakest selected flat and dominates all rejected rises. The displaced flat is now below every selected rise and no higher than any remaining selected flat. Previously rejected flats remain below or tied with the cutoff. Induction gives a top set when swaps stop, including ties.

An entrant is rising. It cannot leave until it becomes flat, and it can never rise again. This gives at most $`n`$ swaps and $`2n`$ switches. The heaps start with at most $`n`$ entries. A switch adds at most one, a swap removes two, and each stale entry is removed once. One final check per batch suffices. The sorts and $`O(n)`$ heap operations cost $`O(n\log n)`$ time and $`O(n)`$ space.

At the saved time sort the $`w_i`$ once more and take the top $`p`$ in their maximizing modes, choosing fixed at ties. Optimizing the threshold for this plan can only improve its score, already $`V_p`$. Hence the plan is optimal. □

**Tight example**  Let $`n\ge2`$, $`p=1`$, $`M=n(n-1)`$, $`s_i=M+\mathbf 1_{\{i=n\}}`$, $`g_i=s_i-i(i-1)`$ and $`f_i=M+2i`$ for $`1\le i\le n`$. Initially $`n`$ wins. Item $`i`$ starts at $`i(i-1)`$ and stops at $`i(i+1)-\mathbf 1_{\{i=n\}}`$. At each stop its peak strictly beats the previous winner. Repairs precede slope changes, so the entrants are $`1,\ldots,n`$. This is tight for this sweep only.

## 06 · Comparison with earlier work

**Published questions**  The preprint [1, p. 12] and journal article [1, p. 9] list both reciprocal cases as open. Observation 4 allows arbitrary weights and sets $`w_i=d_i`$ in a hardness transfer. That substitution does not give $`w_i=1/d_i`$.

**Closest reduction**  Goerigk and Khosravi [4, Theorem 1] already force equality with a budget $`V-1`$ and a cost cap $`V`$. Their constraint requires an item to survive. Here the anchor encodes both inequalities in one worst-case cost, with loss tied to inverse charge and a prescribed selection size. The unit gap itself is an existing idea.

**Different feasible sets**  Poss [5] considers knapsack polytopes. The example on page 1 separates fractional switches from discrete activation. Brauner et al. [6] allow a choice after the scenario is known and charge deviation ratios. Here both vectors are fixed in advance. Constant fixed costs let me choose $`x=y`$. The coupled case uses the same reduction. I make no claim that overlap itself causes hardness.

**Algorithmic comparison**  Bertsimas and Sim [3, Theorem 3] reduce robust optimization to nominal solves. Lee and Kwon [7] reduce their number. I keep the best $`p`$ items between thresholds and bound the number of exchanges over the entire scan. For Any-Car $`(p)`$, [1, Theorem 1] gives $`O(\min\{np^2+n\log n,n^2\})`$. Theorem 2 improves that upper bound if $`p^2/\log n\to\infty`$. For fixed $`p`$ the bounds agree in order. The comparison counts exact arithmetic operations.

For single W-Dis-Vol, a full increase costs $`w_i d_i=1`$ when $`w_i=1/d_i`$ [1, Observation 5]. The sweep applies there too. It gives no such bound for the coupled problem or for reciprocal support charges.

I found no earlier exact match. Goerigk, Henke and Wulf [8] study two-stage selection, where the second choice can depend on the scenario. The [search record](https://github.com/somoore/The-Alias-Problem/blob/main/paper/priority.md) gives the scope and limits of the comparison.

## 07 · Verification and limits

**Budget equality**  For SUBSET SUM with values $`(2,2)`$ and target $`1`$, padding gives $`(3,3,1,1)`$ and $`B=3`$. The no-instance becomes a yes-instance if a support must cost strictly less than one after scaling. The two ones plus the anchor hit equality, so that attack disappears. Switching to discrete normalized volume also flips the answer. Both changes are tested.

**Rounding**  For the singleton $`2^{60}`$ with target $`2^{60}`$, rounding just the dyadic deviations to $`p=1`$ changes yes to no. Exact arithmetic matters.

**Formal scope**  Lean 4.37.1 checks Theorem 1 and the dyadic result. `Optimum.lean` connects the threshold to the attained minimum. The reductions use binary SUBSET SUM from CSLib Frontier [9].

`SweepPlan.lean` checks optimality for real costs, at most $`n`$ strict swaps and at most $`2n+1`$ recorded values. The heap implementation and the time and space bounds are outside Lean.

Run `make verify` at the [repository root](https://github.com/somoore/The-Alias-Problem). Synthetic tests include 1,090 source inputs per reduction, 3,104 prefix cases, 4,000 comparisons with a separate dynamic program and 99 examples attaining the swap bound.

**Conclusion**  With reciprocal charges, one sort checks a plan, yet deciding whether a plan meets the threshold is NP-complete. The sweep relies on a different assumption. Every positive increase costs the same.

### References

[1] A. Lhomme et al. (2026). [Robust single-stage selection problems with budgeted uncertainty](https://doi.org/10.1016/j.tcs.2026.116269). Theor. Comput. Sci. 1087, 116269. [Preprint](https://arxiv.org/abs/2511.01416).

[2] Cornell CS 4820 (2018). [Subset Sum is NP-complete](https://www.cs.cornell.edu/courses/cs4820/2018fa/lectures/subset_sum.pdf). Lecture notes.

[3] D. Bertsimas and M. Sim (2003). [Robust discrete optimization and network flows](https://doi.org/10.1007/s10107-003-0396-4). Math. Program. 98, 49–71.

[4] M. Goerigk and M. Khosravi (2025). [Robust combinatorial optimization problems under budgeted interdiction uncertainty](https://doi.org/10.1007/s00291-024-00772-0). OR Spectrum 47, 255–285.

[5] M. Poss (2018). [Robust combinatorial optimization with knapsack uncertainty](https://doi.org/10.1016/j.disopt.2017.09.004). Discrete Optim. 27, 88–102.

[6] N. Brauner et al. (2024). [A single representative min–max–min robust selection problem with alternatives and budgeted uncertainty](https://doi.org/10.1016/j.dam.2024.02.005). Discrete Appl. Math. 349, 106–112.

[7] T. Lee and C. Kwon (2014). [A short note on the robust combinatorial optimization problems with cardinality constrained uncertainty](https://doi.org/10.1007/s10288-014-0270-7). 4OR 12, 373–378.

[8] M. Goerigk, D. Henke and L. Wulf (2026). [The Complexity Landscape of Two-Stage Robust Selection Problems with Budgeted Uncertainty](https://arxiv.org/abs/2602.16465). Preprint, arXiv 2602.16465.

[9] CSLib Frontier. [Binary SUBSET SUM](https://github.com/cslib-community/cslib-frontier/blob/061333a4d0af8cc65a1521ac3e6fb79d9cd52e3b/CslibFrontier/Computability/Complexity/Problems/SubsetSum.lean). Lean source, commit 061333a4d0af.
