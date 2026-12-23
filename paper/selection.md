# Robust Selection Under Reciprocal Cardinality Budgets

## Two decision problems and a unit-charge algorithm

Scott Moore · Working paper 0.1.1 · 23 December 2026

[PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/selection.pdf) · [LaTeX](selection.tex) · [Proof index](../RESEARCH.md)

**Abstract**  Lhomme et al. [1, Section 5] ask what happens when activating an increase of size $`d_i`$ costs $`1/d_i`$. I propose an NP-completeness proof for both single-stage decision problems, even at budget one. A second reduction uses nearly equal dyadic deviations. With unit charges instead, a sweep solves the single family in $`O(n\log n)`$ operations and linear space.

### Why the reciprocal rule matters

A larger deviation does more damage at its endpoint and costs less to activate. For a given plan the adversary can sort once and take a prefix. The question is whether this also makes choosing the plan easy.

The reduction uses a small extra deviation, the anchor. Every original can be hit at once. The adversary can add the anchor to all selected originals only if their source sum falls short of the target. The anchor penalizes shortfalls. The fully increased originals penalize excesses.

### Three budgets that give different answers

For a selected item with $`d=4`$ and $`\Gamma=1/8`$, a support charge of $`1/4`$ blocks every positive increase. A normalized volume budget $`\delta/4\le\Gamma`$ allows loss $`1/2`$. Relaxing a binary activation to $`0\le z\le1`$ with $`z/4\le\Gamma`$ and $`\delta\le4z`$ allows loss $`2`$.

Sections 1–3 give the two reductions. Sections 4–5 treat a different, unit-charge problem. Sections 6–7 compare prior results and describe attempts to falsify the proofs. These are proposed classifications. Priority remains open.

## 01 · Decision problems

Let $`C,c,d`$ be nonnegative rational vectors of length $`n\ge1`$, with $`d_i>0`$. Fix a positive rational budget $`\Gamma`$ and rational threshold $`T`$. Encode all numbers in binary. Choose $`x,y\in\{0,1\}^n`$ before the adversary moves. Does some feasible plan have cost at most $`T`$?

```math
F(x,y)=C^\top x+c^\top y+\max_{\delta\in\mathcal U}\delta^\top y,
```

```math
\mathcal U=\left\{0\le\delta\le d:\sum_{i:\delta_i>0}\frac1{d_i}\le\Gamma\right\}.
```

Here $`\delta`$ is real and $`0\le k\le p\le n`$ are integers. The two feasible sets follow [1, Section 2].

**Single**  W-Con-Car $`(p)`$ selects $`p`$ distinct items, each in one mode. Require $`\sum_i(x_i+y_i)=p`$ and $`x^\top y=0`$.

**Coupled**  W-Con-Car $`(p,k)`$ requires $`\sum_i x_i=\sum_i y_i=p`$ and $`x^\top y\ge p-k`$. Both costs apply on the overlap.

**Theorem 1 (proposed)**  Both decision problems are NP-complete with $`\Gamma=1`$ and variable $`p`$. The coupled reduction works for every allowed $`k`$, including fixed $`k=1`$.

### Membership in NP

For a certificate $`(x,y)`$, check feasibility and discard increases outside $`y`$. For each affordable set, allow increases only on that set, including zero. These closed boxes form a finite union on which the maximum exists. Increasing every active coordinate to its endpoint preserves its support charge.

Order the selected deviations from largest to smallest. Among all supports of a given size the prefix has both minimum charge and maximum loss. Hence the longest affordable prefix is optimal, including ties. Compare rationals by cross multiplication. Products of denominators have bit length bounded by the sum of their bit lengths, so the check is polynomial.

## 02 · The anchor reduction

**Source**  Ask if exactly $`q`$ of some positive integers $`v_i`$ sum to $`B\ge1`$. From SUBSET SUM [2] with $`m\ge1`$ nonnegative integers $`a_i`$ and positive target $`b`$, take all $`a_i+1`$, append $`m`$ ones, and put $`q=m`$, $`B=b+m`$. Pad a solution with ones. Conversely subtract one per selected entry to recover a subset summing to $`b`$. Trivial targets can be decided directly.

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

Now charge one unit per positive increase in the single family. Put $`a=\lfloor\Gamma\rfloor`$. The adversary can fully increase up to $`a`$ uncertain items. This covers continuous cardinality and the discrete endpoint model for $`d_i>0`$. The discrete comparison assumes positive deviations. Charging a zero deviation just because $`\delta_i=d_i=0`$ would consume budget.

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

Convexity lets us defer rank repairs to the next endpoint.

### Sweep in increasing time

For $`p=0`$ return the empty plan. Initialize all scores at $`h_i`$ and select the largest $`p`$. Maintain two heaps, one for the lowest selected flat and one for the highest rejected rise, keyed respectively by value and by intercept $`g_i`$. Track membership, slope and base per item. If the selected bases sum to $`S`$ and $`r`$ selected scores rise, evaluate $`S+(r-a)t`$ in constant time.

At zero and each distinct event time $`t`$, use the slopes from the preceding interval. While the best rejected rise strictly exceeds the weakest selected flat, swap them. Stop if either heap is empty. Apply the batch of slope switches, including any starts at zero. Each switch preserves value. Update the bases, membership and heap entries after each change. Record a maximizing time.

### Invariant and total work

At the previous endpoint every selected value dominated every outsider. Equal slopes keep their order. A rejected flat cannot overtake a selected rise. Only rejected rises can overtake selected flats.

Each incoming rise dominates the remaining rejected rises and is dominated by every already selected rise. Therefore a displaced flat is below every selected rise and no higher than the surviving selected flats. Previously rejected flats also remain below or tied with the new cutoff. Induction gives a top set when repairs end. Strict swaps suffice even with simultaneous ties.

Charge each strict swap to the incoming index. It enters while rising. Only a flat item can leave, so it cannot leave until its rise ends. It will never rise again. Thus there are at most $`n`$ swaps and $`2n`$ switches. Indexed heaps or lazy deletion with version tags use linear total entries. Sorting and heap work cost $`O(n\log n)`$ operations.

At the best time, sort the $`w_i`$ once more and take the best $`p`$ in their maximizing modes. Its guarantee is at least the saved value by maximizing over $`t`$ for that plan, and at most $`V_p`$ by definition. This proves optimality and the bound. □

**Tight example**  Let $`n\ge2`$, $`p=1`$, $`M=n(n-1)`$, $`s_i=M+\mathbf 1_{\{i=n\}}`$, $`g_i=s_i-i(i-1)`$ and $`f_i=M+2i`$ for $`1\le i\le n`$. Initially $`n`$ wins. Item $`i`$ starts at $`i(i-1)`$ and stops at $`i(i+1)-\mathbf 1_{\{i=n\}}`$. At each stop its peak strictly beats the previous winner. Repairs precede slope changes, so the entrants are $`1,\ldots,n`$. This is tight for this sweep only.

## 06 · Comparison with earlier work

**Published questions**  The November 2025 preprint [1, p. 12] and the journal article [1, p. 9] list both reciprocal cardinality problems as open. Observation 4 allows arbitrary weights and sets $`w_i=d_i`$ in a hardness transfer. That substitution does not give $`w_i=1/d_i`$.

**Closest reduction**  Goerigk and Khosravi [4, Theorem 1] already force equality with a budget $`V-1`$ and a cost cap $`V`$. Their constraint requires an item to survive. Here the anchor encodes both inequalities in one worst-case cost, with loss tied to inverse charge and a prescribed selection size. The unit gap itself is an existing idea.

**Different feasible sets**  Poss [5] considers knapsack polytopes. The example on page 1 separates fractional switches from discrete activation. Brauner et al. [6] allow a choice after the scenario is known and charge deviation ratios. Here both vectors are fixed in advance. The coupled hardness follows by choosing $`x=y`$, so it adds no separate overlap gadget.

**Algorithmic comparison**  Bertsimas and Sim [3, Theorem 3] reduce robust optimization to nominal solves. Lee and Kwon [7] reduce their number. The sweep reuses the selected set between thresholds. For Any-Car $`(p)`$, [1, Theorem 1] gives $`O(\min\{np^2+n\log n,n^2\})`$. Theorem 2 improves that upper bound if $`p^2/\log n\to\infty`$. For fixed $`p`$ the bounds agree in order. The comparison counts exact arithmetic operations.

Observation 5 in [1] transfers the sweep to single W-Dis-Vol with $`w_i=1/d_i`$ because every full increase costs $`w_i d_i=1`$. The sweep does not solve the coupled family or reciprocal support pricing.

The literature search found no matching classification or earlier matching sweep. The [search record](https://github.com/somoore/The-Alias-Problem/blob/main/paper/priority.md) lists scope and blind spots. Independent review and priority checks remain necessary.

## 07 · How to challenge the results

**Change the rule**  For SUBSET SUM with values $`(2,2)`$ and target $`1`$, padding gives $`(3,3,1,1)`$ and $`B=3`$. The no-instance becomes a yes-instance if a support must cost strictly less than one after scaling. The two ones plus the anchor hit equality, so that attack disappears. Switching to discrete normalized volume also flips the answer. Both changes are tested.

**Change the precision**  For the singleton $`2^{60}`$ with target $`2^{60}`$, rounding just the dyadic deviations to $`p=1`$ changes yes to no. Exact arithmetic matters.

**Formal scope**  Lean 4.37.1 checks Theorem 1 and the dyadic proposition. The proofs use [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/blob/061333a4d0af8cc65a1521ac3e6fb79d9cd52e3b/CslibFrontier/Computability/Complexity/Problems/SubsetSum.lean#L592) for binary SUBSET SUM, polynomial-time reductions and NP membership. They cover real perturbations, both decision families and the verifier on arbitrary inputs. The common denominators used in Lean can exceed the individual ones. Their bit lengths remain polynomial.

`Sweep.lean` checks natural-number identities, local exchanges and a $`p+n`$ bound for abstract traces. The sharper $`n`$ bound, trace realization, rational case and complexity are paper arguments.

Run `make verify` at the [repository root](https://github.com/somoore/The-Alias-Problem). The tests compare against direct enumeration and a separate dynamic program. They include 1,090 raw source inputs per reduction, 3,104 prefix cases, 4,000 sweep comparisons with plan recovery and 99 examples attaining the swap bound. These checks are finite.

### References

[1] A. Lhomme et al. (2026). [Robust single-stage selection problems with budgeted uncertainty](https://doi.org/10.1016/j.tcs.2026.116269). Theor. Comput. Sci. 1087, 116269. [Preprint](https://arxiv.org/abs/2511.01416).

[2] Cornell CS 4820 (2018). [Subset Sum is NP-complete](https://www.cs.cornell.edu/courses/cs4820/2018fa/lectures/subset_sum.pdf). Lecture notes.

[3] D. Bertsimas and M. Sim (2003). [Robust discrete optimization and network flows](https://doi.org/10.1007/s10107-003-0396-4). Math. Program. 98, 49–71.

[4] M. Goerigk and M. Khosravi (2025). [Robust combinatorial optimization problems under budgeted interdiction uncertainty](https://doi.org/10.1007/s00291-024-00772-0). OR Spectrum 47, 255–285.

[5] M. Poss (2018). [Robust combinatorial optimization with knapsack uncertainty](https://doi.org/10.1016/j.disopt.2017.09.004). Discrete Optim. 27, 88–102.

[6] N. Brauner et al. (2024). [A single representative min–max–min robust selection problem with alternatives and budgeted uncertainty](https://doi.org/10.1016/j.dam.2024.02.005). Discrete Appl. Math. 349, 106–112.

[7] T. Lee and C. Kwon (2014). [A short note on the robust combinatorial optimization problems with cardinality constrained uncertainty](https://www.chkwon.net/papers/lee20144or.pdf). Author manuscript.

Synthetic examples. AI assisted with writing, code and proofs. This draft has not been independently peer reviewed.
