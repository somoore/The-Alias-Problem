# Robust Selection Under Reciprocal Cardinality Budgets

*Two decision problems and a unit-charge algorithm*

**Scott Moore** · Security researcher<br>
Version 0.1.4 · 23 December 2026<br>
Working paper awaiting peer review

[PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/selection.pdf) · [LaTeX](selection.tex) · [Proof index](../RESEARCH.md#robust-selection-proofs)

## Abstract

I study two robust selection problems. Before costs increase, select $`p`$ items in either of two modes, or select $`p`$ per mode with a minimum overlap. Any positive increase on item $`i`$ costs the adversary $`1/d_i`$, where $`d_i>0`$ is the largest allowed increase. Sorting suffices to check a plan.

Deciding whether some plan meets a cost limit is NP-complete in both models, even at budget one. The result persists for nearly equal dyadic deviations. For unit charges, a two-heap sweep solves the first problem in $`O(n\log n)`$ operations in a streaming model with unit-cost exact arithmetic and indexing.

**Keywords** · Robust selection, budgeted uncertainty, NP-completeness, sweep algorithms

### Reciprocal charges

Lhomme et al. [1, Section 5] left the complexity of two reciprocal cases open. A larger deviation costs less to activate and does more damage. This gives a greedy rule for attacking a fixed plan.

I encode a SUBSET SUM instance by adding one item, the anchor. A sum below the target leaves enough budget to hit the anchor too. A sum above the target already costs too much. Only equality passes. The second construction needs no anchor.

### Three budgets that give different answers

Take a selected item with $`d=4`$ and $`\Gamma=1/8`$.

- **Support charge.** The charge $`1/4`$ blocks every positive increase.
- **Normalized volume.** The constraint $`\delta/4\le\Gamma`$ allows loss $`1/2`$.
- **Fractional activation.** Relaxing a binary activation to $`0\le z\le1`$ with $`z/4\le\Gamma`$ and $`\delta\le4z`$ allows loss $`2`$.

Section 5 gives the heap algorithm. Section 6 compares it with earlier bounds. Section 7 states what Lean checks.

## 01 · Decision problems

Let $`C,c,d`$ be nonnegative rational vectors of length $`n\ge1`$, with $`d_i>0`$. Fix a positive rational budget $`\Gamma`$ and rational threshold $`T`$. Encode all numbers in binary. Choose $`x,y\in\{0,1\}^n`$ before the adversary moves.

Does some feasible plan have cost at most $`T`$?

```math
\begin{aligned}
F(x,y) &= C^\top x+c^\top y\\[3pt]
       &\quad +\max_{\delta\in\mathcal U}\delta^\top y.
\end{aligned}
```

The uncertainty set $`\mathcal U`$ consists of the perturbations satisfying both conditions

```math
\begin{gathered}
0\le\delta\le d,\\[4pt]
\sum_{i:\delta_i>0}\frac{1}{d_i}\le\Gamma.
\end{gathered}
```

Here $`\delta`$ is a real vector and $`0\le k\le p\le n`$ are integers. I use the feasible sets in [1, Section 2]. The reciprocal rule needs positive $`d_i`$.

**Single.** W-Con-Car $`(p)`$ selects $`p`$ distinct items, each in one mode. Require $`\sum_i(x_i+y_i)=p`$ and $`x^\top y=0`$.

**Coupled.** W-Con-Car $`(p,k)`$ requires $`\sum_i x_i=\sum_i y_i=p`$ and $`x^\top y\ge p-k`$. Both costs apply on the overlap.

### Theorem 1

With $`p`$ part of the input, both threshold problems are NP-complete even at $`\Gamma=1`$. The construction works for every allowed overlap bound, including fixed $`k=1`$ in the coupled case.

The source asks for the minimum of $`F`$. There are finitely many plans and each attains its worst cost. Thus a yes answer means exactly $`\min F\le T`$. Computing that minimum is NP-hard. The classification as NP-complete applies to the decision question.

### Membership in NP

For a certificate $`(x,y)`$, check feasibility and discard increases outside $`y`$. For each affordable set, allow increases only on that set, including zero. These closed boxes form a finite union on which the maximum exists. Increasing every active coordinate to its endpoint preserves its support charge.

Order the selected deviations from largest to smallest. Among all supports of a given size the prefix has both minimum charge and maximum loss. Hence the longest affordable prefix is optimal, including ties.

Use exact rational comparisons. Products of denominators have bit length bounded by the sum of their bit lengths, so the check is polynomial.

## 02 · The anchor reduction

### Source problem

Ask if exactly $`q`$ of some positive integers $`v_i`$ sum to $`B\ge1`$. From SUBSET SUM [2] with $`m\ge1`$ nonnegative integers $`a_i`$ and positive target $`b`$, take all $`a_i+1`$, append $`m`$ ones, and put $`q=m`$, $`B=b+m`$. Pad a solution with ones.

Conversely subtract one per selected entry to recover a subset summing to $`b`$. For target zero use a fixed yes-instance. An empty list with positive target is a no-instance.

### Construction

Use one additional item, the anchor. Set

```math
\begin{gathered}
W=1+\sum_i v_i,\\[3pt]
D=W(B+1),\\[3pt]
\Gamma=\frac{W+B-1}{D},\\[5pt]
p=q+1,\quad T=qD+B.
\end{gathered}
```

For each original item take $`d_i=D/v_i`$ and $`c_i=D+v_i-d_i\ge0`$. Set $`d_\star=D/W=B+1`$ and $`c_\star=0`$.

In the single family set every $`C_i=T+1`$. A qualifying plan can use only uncertain choices.

In the coupled family set every $`C_i=0`$. Take $`x=y`$ for any size-$`p`$ choice of $`y`$. This costs nothing extra and gives full overlap, even for $`k=0`$.

### Why the anchor detects equality

All original increases fit together since they cost $`(W-1)/D`$. Choosing $`q+1`$ originals without the anchor therefore costs at least $`(q+1)D>T`$ in the worst case.

With the anchor, let $`S`$ be the sum of the $`q`$ selected original values. All selected increases fit exactly when $`S+W\le W+B-1`$, or $`S<B`$.

Otherwise an attack including the anchor must forgo a larger deviation, since $`v_i<W`$ for every original. The adversary then takes every selected original and skips the anchor.

The exact worst cost is

```math
qD+S+(B+1)\mathbf{1}_{\{B>S\}}.
```

It is at most $`T`$ precisely for $`S=B`$. Equality in the support constraint at $`S=B-1`$ matters.

### Normalizing the budget

Multiply all $`C,c,d,T`$ by the constructed positive $`\Gamma`$. All reciprocal charges divide by $`\Gamma`$, so budget one permits exactly the same supports. Costs and threshold scale together.

The bit length of each displayed fraction is

```math
\begin{aligned}
O\big(&\log W+\log(B+1)\\
     &+\log(p+1)\big).
\end{aligned}
```

This completes the proof of Theorem 1. □

### Example before scaling

For $`(v_1,v_2,v_3)=(1,2,3)`$, $`q=2`$ and $`B=4`$, we get $`D=35`$ and $`T=74`$. With the anchor, sums $`3,4,5`$ cost $`78,74,75`$. Only the middle sum passes. This reduction does not show strong NP-hardness.

## 03 · Nearly equal deviations

### Proposition

Both decisions remain NP-complete for $`p>0`$, $`\Gamma=1`$, $`C_i=p+1`$ and positive dyadic data satisfying $`|c_i-1|<2^{-n}`$ and $`|d_i-p|<2^{-n}`$. The derived reciprocal charges can be general rationals.

**Proof.** Use the padded source with $`n=2p`$, $`p=q\ge1`$ and $`1\le B\le\sum_i v_i`$. Before padding, replace target zero by the yes-instance $`((2),2)`$ and targets above the total by the no-instance $`((2),1)`$. There is no anchor.

Take the smallest powers of two $`W>\sum v_i`$ and $`N\ge p`$. Define

```math
\begin{gathered}
U=2^n W,\quad A=8NWU,\\[4pt]
h_i=\frac{B-1/2-pv_i}{A}.
\end{gathered}
```

The deviations, costs and threshold are

```math
\begin{aligned}
d_i &= p+h_i,\\[3pt]
c_i &= 1+v_i/U-h_i,\\[3pt]
T &= p^2+(B+1/2)/U.
\end{aligned}
```

We have $`|h_i|<pW/A\le1/(8U)`$. Since $`v_i\le W-1`$, both proximity bounds follow.

Individual denominator bit lengths are $`O(n+\log W)`$. For $`p>1`$, any $`p-1`$ charges sum to less than one since $`d_i>p-1`$. For $`p=1`$ the empty support fits.

### Expanding the reciprocal charges

For $`p`$ uncertain choices summing to $`S`$ in the source, use the identity

```math
\begin{aligned}
\frac{1}{p+h}
 &= \frac{1}{p}-\frac{h}{p^2}\\[4pt]
 &\quad +\frac{h^2}{p^2(p+h)}.
\end{aligned}
```

Summing over the selected items gives

```math
\begin{aligned}
\sum_i\frac{1}{p+h_i}
 &=1+R\\[3pt]
 &\quad +\frac{S-B+1/2}{pA},\\[6pt]
R &=\sum_i\frac{h_i^2}{p^2(p+h_i)}.
\end{aligned}
```

Since $`d_i>p/2`$ and $`A\ge8pW^2`$, we obtain

```math
0\le R<\frac{2W^2}{A^2}\le\frac{1}{4pA}.
```

- If $`S\le B-1`$, the charge is below one by at least $`1/(4pA)`$.
- If $`S\ge B`$, the charge is above one by at least $`1/(2pA)`$.

### Comparing the worst cost with the threshold

With a fixed choice in the single family, at most $`p-1`$ uncertain choices remain. They can all be hit.

Each fully increased item costs $`p+1+v_i/U`$, so the total is at least $`p(p+1)>T`$. With all choices uncertain and $`S<B`$ the same bound holds.

For $`S\ge B`$, the adversary omits one smallest deviation. The worst cost is

```math
p^2+S/U-\min_{i:y_i=1} h_i .
```

Its distance from $`p^2+S/U`$ is less than $`1/(8U)`$, so precisely $`S=B`$ passes. In the coupled family add $`p(p+1)`$ to $`T`$ for the fixed choices and use $`x=y`$ to extend every $`y`$. □

Costs, deviations and threshold share a power-of-two denominator. Precision grows with the input. Rounding all $`d_i`$ to $`p`$ makes every size-$`p`$ support fit.

## 04 · Unit charges

Now charge one unit per positive increase in the single family. Put $`a=\lfloor\Gamma\rfloor`$. The adversary can fully increase up to $`a`$ uncertain items. This covers continuous cardinality and the discrete endpoint model for $`d_i>0`$. Charging a zero deviation just because $`\delta_i=d_i=0`$ would consume budget.

### Theorem 2

For this version of Any-Car $`(p)`$, the sweep returns an optimal plan and a worst attack. In the streaming model of Section 7 it uses $`O(n\log n)`$ operations and $`O(n)`$ live records. Exact arithmetic, comparisons and indexed access each cost one unit.

### From cost to score

Choose $`H\ge\max_i\{C_i,c_i+d_i\}`$. Set $`s_i=H-C_i`$, $`f_i=H-c_i`$, $`g_i=H-c_i-d_i`$.

An item's fixed score is $`s_i`$. Its uncertain score falls from $`f_i`$ to $`g_i`$. For every attack the score plus cost is $`pH`$, so optimal worst cost equals $`pH-V_p`$, where $`V_p`$ is the maximum guaranteed score.

Write $`L_j`$ for the sum of the $`j`$ largest entries, padding nonnegative lists with zeros. For the losses $`d`$ on the selected uncertain items, write $`r_+=\max(0,r)`$. The threshold argument in robust optimization [3] gives

```math
\begin{aligned}
L_a(d)&=\min_{t\ge0}\Phi(t),\\[4pt]
\Phi(t)&=at+\sum_i(d_i-t)_+.
\end{aligned}
```

Each of the largest $`a`$ losses contributes at most $`t`$ plus its excess. Taking $`t`$ equal to the loss of rank $`a`$ in descending order gives equality, including ties.

Use zero if all losses fit. For $`a=0`$, use the maximum loss, or zero for an empty list.

### Proof of Theorem 2

Subtract this minimum from the unattacked score. Maximization over plans and over $`t`$ commute. At fixed $`t`$, the uncertain mode contributes $`u_i(t)`$, where

```math
\begin{aligned}
u_i(t)&=f_i-(d_i-t)_+\\[3pt]
      &=\min(f_i,g_i+t).
\end{aligned}
```

Choose a mode independently per item, then retain the best $`p`$.

```math
\begin{gathered}
w_i(t)=\max\{s_i,u_i(t)\},\\[5pt]
V_p=\max_{t\ge0}\{L_p(w(t))-at\}.
\end{gathered}
```

With $`h_i=\max(s_i,g_i)`$ the score is constant if $`f_i\le h_i`$. Otherwise it rises at slope one from time $`h_i-g_i`$ to $`f_i-g_i`$ and is flat before and after.

Between consecutive switches the objective is a maximum of affine subset sums minus $`at`$, hence convex. Zero and the switch times suffice, since the final tail cannot increase.

## 05 · Maintaining the best items

### Sweep in increasing time

For $`p=0`$ return the empty plan. Start with the top $`p`$ at zero, all flat. Use a min-heap for selected flat scores and a max-heap for rejected rising scores keyed by $`g_i`$. Each score has a base and slope. If selected bases sum to $`S`$ and $`r`$ selected scores rise, evaluate $`S+(r-a)t`$ in constant time.

At each event $`t`$, including zero, use the incoming slopes. Swap the highest rejected rise with the lowest selected flat while both exist and the rise strictly beats the flat.

Then apply all slope changes at $`t`$. They preserve values. Update the heaps and totals after each change. Save a maximizing time.

### Invariant and total work

Every selected item was at least as good as every outsider at the last endpoint. Equal slopes preserve order. Only a rejected rise can pass a selected flat.

Each entrant beats the weakest selected flat and dominates all rejected rises. The displaced flat cannot beat a selected rise or a remaining selected flat. Rejected flats stay below or tied with the cutoff. Thus the set is ranked when swaps stop.

An entrant cannot leave until it becomes flat. It can never rise again. This gives at most $`n`$ swaps and $`2n`$ switches.

The heaps start with at most $`n`$ entries. A switch adds at most one, a swap removes two, and each stale entry is removed once. One final check per batch suffices. Each heap operation takes $`O(\log n)`$ comparisons. Including the sorts, the streaming sweep uses $`O(n\log n)`$ operations and $`O(n)`$ live records.

### Recovering the plan and the worst attack

Save only the best time. Sort the scores there, take the top $`p`$ and choose fixed at ties. Optimizing the threshold for this plan can only improve its score, already $`V_p`$.

For the full triple in [1, Section 2], sort the selected uncertain deviations. Fully increase the largest $`a`$ (or all if fewer) and set every other increase to zero. □

### Tight example

Let $`n\ge2`$, $`p=1`$, $`M=n(n-1)`$, $`s_i=M+\mathbf 1_{\{i=n\}}`$, $`g_i=s_i-i(i-1)`$ and $`f_i=M+2i`$ for $`1\le i\le n`$. Initially $`n`$ wins.

Item $`i`$ starts at $`i(i-1)`$ and stops at $`i(i+1)-\mathbf 1_{\{i=n\}}`$. At each stop its peak strictly beats the previous winner. Repairs precede slope changes, so the entrants are $`1,\ldots,n`$. This is tight for this sweep only.

## 06 · Comparison with earlier work

### Published questions

The journal [1, p. 9] and preprint [10, p. 12] leave both reciprocal cases open. For arbitrary weights, Observation 4 in [1] reports $`\Sigma_2^p`$-hardness for both families. Its transfer uses $`w_i=d_i`$. With $`w_i=1/d_i`$, larger losses are cheaper to activate. Sorting now verifies a plan in polynomial time. The anchor reduction makes both threshold problems NP-complete.

### Closest reduction

Goerigk and Khosravi [4, Theorem 1] already force equality with a budget $`V-1`$ and a cost cap $`V`$. Their constraint requires an item to survive. Here the anchor encodes both inequalities in one worst-case cost, with loss tied to inverse charge and a prescribed selection size. The unit gap itself is an existing idea.

### Different feasible sets

Poss [5] considers knapsack polytopes. The [example with three budgets](#three-budgets-that-give-different-answers) separates fractional switches from discrete activation. Brauner et al. [6] allow a choice after the scenario is known and charge deviation ratios. Here both vectors are fixed in advance.

Constant fixed costs let me choose $`x=y`$. The coupled case uses the same reduction. I make no claim that overlap itself causes hardness.

### Comparing the algorithms

Bertsimas and Sim [3, Theorem 3] reduce robust optimization to nominal solves. Lee and Kwon [7] reduce their number. I keep the best $`p`$ items between thresholds and bound the number of exchanges over the entire scan.

For single Any-Car $`(p)`$, Theorem 1 of the preprint [10, p. 6] states $`O(np^2)`$. Including sorting and a quadratic alternative, the journal version [1, Theorem 1, p. 5] gives

```math
O(\min\{np^2+n\log n,n^2\}).
```

I compare Theorem 2 with the journal bound, counting exact arithmetic operations and comparisons. The sweep improves the order when $`p^2/\log n\to\infty`$. For fixed $`p`$ both bounds are $`O(n\log n)`$.

For single W-Dis-Vol, a full increase costs $`w_i d_i=1`$ when $`w_i=1/d_i`$ [1, Observation 5]. The sweep applies there too. It gives no such bound for the coupled problem or for reciprocal support charges.

Goerigk, Henke and Wulf [8] allow the second choice to depend on the scenario. I found no earlier classification for these two single-stage reciprocal cases. The [search record](https://github.com/somoore/The-Alias-Problem/blob/main/paper/priority.md) gives the scope and limits of the comparison.

## 07 · Verification and limits

### Budget equality

For SUBSET SUM with values $`(2,2)`$ and target $`1`$, padding gives $`(3,3,1,1)`$ and $`B=3`$. The no-instance becomes a yes-instance if a support must cost strictly less than one after scaling. That excludes the two ones plus the anchor. Discrete normalized volume also flips the answer.

### Rounding

For the singleton and target $`2^{60}`$, rounding the dyadic deviations to $`p=1`$ changes yes to no.

### What Lean checks

Lean 4.37.1 checks both NP-completeness proofs. `Optimum.lean` connects the threshold to the attained minimum. I use CSLib Frontier’s binary SUBSET SUM [9].

Lean checks optimality over the reals, including ties and the worst attack. It bounds swaps, pushes, pops and comparisons per heap operation. The streaming model charges at most $`16n`$ heap operations across the sweep and four sorts.

`heap_bounds` in `SweepResult.lean` bounds the formulas `Budget.work` and `Budget.space` in `SweepCost.lean`. The model saves only the best time. The Lean definitions are noncomputable and retain the full log. The bounds exclude bit costs and Python runtime.

### Reproducing the checks

Run `make verify` at the [repository root](https://github.com/somoore/The-Alias-Problem). Tests include 1,400 checks of the full triple, 4,000 comparisons with a dynamic program and 99 tight examples.

## Conclusion

Sorting checks a plan under reciprocal charges. Finding one that meets the threshold is NP-hard. The sweep needs equal charges.

## References

**[1]** A. Lhomme et al. (2026). [Robust single-stage selection problems with budgeted uncertainty](https://doi.org/10.1016/j.tcs.2026.116269). Theor. Comput. Sci. 1087, 116269.

**[2]** M. R. Garey and D. S. Johnson (1979). *Computers and Intractability*. W. H. Freeman, p. 223, SP13.

**[3]** D. Bertsimas and M. Sim (2003). [Robust discrete optimization and network flows](https://doi.org/10.1007/s10107-003-0396-4). Math. Program. 98, 49–71.

**[4]** M. Goerigk and M. Khosravi (2025). [Robust combinatorial optimization problems under budgeted interdiction uncertainty](https://doi.org/10.1007/s00291-024-00772-0). OR Spectrum 47, 255–285.

**[5]** M. Poss (2018). [Robust combinatorial optimization with knapsack uncertainty](https://doi.org/10.1016/j.disopt.2017.09.004). Discrete Optim. 27, 88–102.

**[6]** N. Brauner et al. (2024). [A single representative min–max–min robust selection problem with alternatives and budgeted uncertainty](https://doi.org/10.1016/j.dam.2024.02.005). Discrete Appl. Math. 349, 106–112.

**[7]** T. Lee and C. Kwon (2014). [A short note on the robust combinatorial optimization problems with cardinality constrained uncertainty](https://doi.org/10.1007/s10288-014-0270-7). 4OR 12, 373–378.

**[8]** M. Goerigk, D. Henke and L. Wulf (2026). [The Complexity Landscape of Two-Stage Robust Selection Problems with Budgeted Uncertainty](https://arxiv.org/abs/2602.16465). Preprint, arXiv 2602.16465.

**[9]** CSLib Frontier. [Binary SUBSET SUM](https://github.com/cslib-community/cslib-frontier/blob/061333a4d0af8cc65a1521ac3e6fb79d9cd52e3b/CslibFrontier/Computability/Complexity/Problems/SubsetSum.lean). Lean source, commit 061333a4d0af.

**[10]** A. Lhomme et al. (2025). [Robust single-stage selection problems with budgeted interval uncertainty](https://arxiv.org/abs/2511.01416). Preprint, arXiv 2511.01416v1.
