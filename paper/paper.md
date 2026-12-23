# The Alias Problem

## AI agent identity under delegated authority

Scott Moore · Research preview 0.1.0 · 23 December 2026

[Download PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/paper.pdf) · [LaTeX source](paper.tex) · [Citation](../CITATION.cff)

My background in automated reasoning and formal verification at AWS shaped the question behind this independent research. When two AI agents share a credential, what would let me prove which agent made a call and whose authority it used?

**Abstract**  Two systems can show the same two candidates for every report, yet one needs a single extra bit and the other can require a full agent identifier. We propose NP-completeness proofs for two open selection cases, give an $`O(n\log n)`$ algorithm for single selection with unit charges, and derive the exact worst-case number of replays needed to detect a change in attribution.

### A small example

A broker routes a call from one of two agents. It knows the pair in order and which slot sent the call. The reviewer receives one of three reports. Each report gives exactly the same candidates in both systems.

| Report | Possible callers | Extra bit if order survives |
|---|---|---|
| 11 | Ash or Bea | 0 for Ash, 1 for Bea |
| 12 | Bea or Cy | 0 for Bea, 1 for Cy |
| 13 | Cy or Ash | 0 for Cy, 1 for Ash |

With a shared order the broker sends the slot. Suppose instead the retained pair can change after dispatch while still including the caller. The broker has to commit to its bit before seeing that change. Section 02 gives a case in which *every* one-bit rule fails.

### What is measured

Two histories are aliases here if they allow a common report and disagree on the caller. We count extra fixed-length payload for one already bound request. A trusted broker must first identify the actual sending agent. The costs of that observation, the roster, request binding, integrity and delivery are outside the bit count. A bit alone cannot authenticate anyone.

In the PDF · Receipts and delegation, pp. 2–6. Two proposed complexity classifications, pp. 7–9. A faster selection algorithm, pp. 10–11. Exact replay bounds, pp. 12–13. Verification and research questions, pp. 14–15.

## 01 · The same names, different costs

Let $`A`$ have $`n\ge 2`$ agents. A history $`h=((u,v),s)`$ has distinct agents $`u,v`$ and slot $`s\in\{0,1\}`$. The sender $`a(h)`$ is $`u`$ in slot zero and $`v`$ in slot one. All ordered pairs and both slots are possible. A broker sees $`h`$ and emits a deterministic symbol $`f(h)`$ before learning which report $`z`$ will survive.

Write $`\mathcal R(h)`$ for the allowed reports. The report alone gives the candidate set $`\mathcal C(z)=\{a(h):z\in\mathcal R(h)\}`$. Identification requires

$$
z\in\mathcal R(h)\cap\mathcal R(k),\quad f(h)=f(k)
\quad\Longrightarrow\quad a(h)=a(k).
$$

This is a zero-error demand on feasible observations. An impossible observation warrants a model check. It identifies nobody.

**Theorem 1**  Consider two rules for the same broker inputs. Under agreement the only report is $`(u,v)`$. Under unrestricted drift any ordered pair of distinct agents containing $`a(h)`$ can be reported. In both models $`\mathcal C((i,j))=\{i,j\}`$ for every $`i\ne j`$. Yet the minimum receipt alphabet sizes are respectively $`2`$ and $`n`$.

**Proof**  Neither rule permits an outside caller. Both slots of the reported pair supply the two named callers in either system. Under agreement the slot suffices. A constant fails on the two slots of one pair.

Under drift choose one broker input $`h_i`$ for each caller $`i`$, for example slot zero with any distinct partner. For any $`i\ne j`$, the report $`(i,j)`$ can arise from both $`h_i`$ and $`h_j`$. Hence $`f(h_i)\ne f(h_j)`$. These $`n`$ distinct symbols are necessary. Sending the caller's index attains the bound. □

**Implication**  The extra payload can grow from 1 to $`\lceil\log_2 n\rceil`$ bits with no change in any displayed candidate set. For a million agents the second figure is 20. Partial drift requires its own analysis.

**Corollary**  A fixed badge depending only on the agent must also be injective under agreement. Any two agents could appear together. Encoding the slot in one bit lets the issuer exploit the pair.

Lean · `roster_candidates`, `same_candidates`, `slot_works`, `no_constant`, `stable_iff`, `alias_gap`

## 02 · The three-agent obstruction

For the table on page 1, the six original broker inputs each emit their own roster report. Add only three possibilities. Slot zero of $`(\text{Ash},\text{Bea})`$ can also yield 13, slot zero of $`(\text{Bea},\text{Cy})`$ can yield 11, and slot zero of $`(\text{Cy},\text{Ash})`$ can yield 12. Both slots of every original pair remain possible. Each report still identifies exactly the same two candidates.

| Slot zero | Possible reports |
|---|---|
| Ash | 11, 13 |
| Bea | 11, 12 |
| Cy | 12, 13 |

Each pair of rows shares a report. There is no report shared by all three.

Each edge requires unequal symbols because its callers differ. A triangle needs three symbols. Sending the caller's name attains three. Every binary rule on these inputs fails, including those allowed to use both the roster and the slot.

### Why a single report misses the problem

After observing 11 a reviewer could ask a broker that still remembers the call whether Ash sent it. A trusted reply would need one bit. But a receipt at dispatch must work for all possible later reports. The broker cannot change the message on learning whether 11 or 13 survived. These are different communication contracts.

**Falsification test**  Run the uncertain example, then delete the three additional possibilities. Keep the same report names. The one-bit verdict changes while each report still names exactly two possible callers.

A concrete test for a broker is to resolve a recorded delegation twice, first against its immutable dispatch roster and then against a reconstructed roster. Check which pairs of issuer inputs now share a possible report.

Lean · `triangle`, `exact_candidates`, `uncertain_impossible`

## 03 · Which bit would work?

For a general history $`h`$, let $`x(h)`$ be everything the broker is permitted to use and $`a(h)`$ the identity we want. Several histories can share an input. Join two inputs $`x,y`$ if some corresponding histories have distinct callers and a common feasible report. Allow loops.

**Theorem 2**  A function $`g`$ on broker inputs identifies the caller exactly when it assigns different symbols to the endpoints of each edge.

**Proof**  An edge with equal symbols exhibits a report and a symbol compatible with different callers. Conversely, every identification failure supplies two such histories and therefore an edge with equal symbols. □

A loop rules out any alphabet. Otherwise, for a finite nonempty graph the smallest alphabet has size equal to its chromatic number. A single bit suffices exactly when the graph is bipartite. Zero bits suffice when no edges exist. Two histories with the same caller add no constraint.

### A condition on roster order

Suppose the broker input is $`(r,s)`$, a roster and slot. For every roster, some report admits both slots with distinct callers. Every successful binary code must then take opposite values within each roster. Set $`b_r=g(r,0)`$. Necessarily

$$
g(r,s)=s\oplus b_r.
$$

For an edge from $`(r,s)`$ to $`(t,u)`$ the precise condition becomes

$$
b_r\oplus b_t=1\oplus s\oplus u.
$$

A consistent assignment gives a valid code by substitution. On the multigraph of rosters with one edge per constraint, summing the right sides by XOR around every closed walk must give zero. Necessity follows by cancellation. For sufficiency pick one bit per component and propagate it along paths. The closed-walk condition makes the result path independent.

If a broker can use opposite orders for the same pair and the reviewer cannot distinguish the order, the raw slot fails. In this isolated example, flipping the convention for one order restores identification. The executable solver works on inputs directly, so it also handles missing local edges.

Lean · `coloring`, `orientations`. The closed-walk interpretation is a paper corollary. The verified solver uses elimination.

## 04 · From rows to a checked receipt

Each input line supplies two distinct agent IDs, the actual slot, and one or more report fields. A fixed value constrains a field. A star allows any natural number. Each row describes one allowed pattern and repeated inputs describe a union of possibilities. Dependencies between fields must be encoded explicitly. Treating two correlated readings as independent wildcards can add impossible reports.

**Overlap lemma**  Two rows admit a common report exactly when no field is fixed to distinct values on both. For each field use the first fixed value, then the second, or zero if neither is fixed. This constructs a shared report. Conversely a shared report must agree with every fixed value. □

**Solver invariant**  The solver keeps a free component name $`p_v`$ and phase $`d_v`$ for each input $`v`$. After processing an edge set, its valid bit assignments are exactly

$$
g(v)=F(p_v)\oplus d_v
$$

for arbitrary Boolean $`F`$. Initially each vertex names itself and every phase is zero. For an edge inside a component, equal phases are impossible and unequal phases require no change. Between components, the edge fixes the XOR of their two free bits. Substitute one name in terms of the other throughout its component. Every solution admits this substitution and every resulting assignment satisfies the new edge. Induction proves both directions. Setting every remaining free bit to zero recovers one solution.

**Bounds**  For $`m`$ rows and $`k`$ fields, pair generation uses $`O(m^2 k)`$ comparisons. The reference implementation stores the edges. Its functional table chains at most $`v-1`$ successful joins for $`v`$ inputs, so the constraint phase uses $`O((e+v)v)`$ elementary operations for $`e`$ listed edges. A queue-based two-coloring could use $`O(e+v)`$ after graph construction. The preview favors a short checkable implementation.

**Verified behavior**  The Lean solver represents every solution through its free bits, reports impossibility exactly when no bit works, and produces a code accepted by the pair check. A failing trial includes two callers and a concrete shared report.

Lean · `overlap_iff`, `witness_correct`, `check_correct`, `solve_correct`, `edge_iff`, `synthesis`, `impossible`, `compiled_passes`

## 05 · Whose authority did Ash use?

A user gives Ash permission to read a file for a support case. A scheduled job gives Ash a second grant to read that same file. Both grants are valid at noon. The service records one successful read at noon under the shared credential. A trusted dispatch receipt identifies Ash. What can we infer about the grant?

| History | Dispatcher | Grant actually used | Visible record |
|---|---|---|---|
| h | Ash | Support case | Ash, read, noon |
| k | Ash | Scheduled job | Ash, read, noon |

Assume each call exercises exactly one grant. Let $`a(h)`$ be the dispatcher and $`b(h)`$ the grant used. On these histories $`a`$ is constant and $`b`$ varies. If the issuer sees the same input in both, the graph of Theorem 2 has a loop for $`b`$. Even an arbitrarily long message computed from that input leaves both grants possible.

### A change we can test

Move the observation to the decision point that selects the grant. Suppose it can bind the actual choice to this request and both parties know the same ordered pair of grants. One bit now identifies the grant. Simply listing all valid grants still produces the same report in both histories.

This is an application of Theorem 2 with a different target. In a system that combines permissions, the target could instead be a set of grants. Authorization under a policy, an observed choice of grant, and a person's intent each require their own definition and evidence.

**For delegation researchers**  Try holding the set of possible callers fixed in a benchmark. Vary when a broker can observe the grant and whether the roster can change. Report which pairs of histories still collide for each target. Candidate counts alone miss these differences.

The next two questions arise when an investigator cannot retain or replay everything. The selection results assume an additive objective. The replay result allows an arbitrary deterministic answer. Neither assumption follows from the receipt theorem.

## 06 · What counts as a failure?

Suppose a team chooses how to retain evidence for $`p`$ actions. A fixed option has a known cost. A cheaper option might require extra work if a record disappears. If these costs add, how does the rule for charging failures change the planning problem?

**Model [6]**  For $`n`$ indices choose two binary vectors $`x,y`$ before any failures. Minimize

$$
C^\top x+c^\top y+\max_{\delta\in\mathcal U}\delta^\top y.
$$

The fixed costs $`C_i`$ and nominal costs $`c_i`$ are nonnegative. Increases are real with $`0\le\delta_i\le d_i`$. Costs, bounds, positive budget $`\Gamma`$ and decision threshold $`T`$ are binary-encoded rationals. Take integers $`0\le k\le p\le n`$ and $`n\ge1`$.

**Single family $`(p)`$**  Choose $`p`$ distinct indices in one mode each. Thus $`\sum_i(x_i+y_i)=p`$ and $`x^\top y=0`$.

**Coupled family $`(p,k)`$**  Choose $`\sum_i x_i=\sum_i y_i=p`$ and require $`x^\top y\ge p-k`$. Pay both costs on the overlap.

### Two questions left open in [6, Section 5]

Take $`d_i>0`$ and charge $`1/d_i`$ once for any positive increase. Thus $`\mathcal U`$ adds the constraint

$$
\sum_{i:\delta_i>0}1/d_i\le\Gamma.
$$

An increase of any positive size incurs the entire charge. For example, at $`d_i=4`$ a budget of $`1/8`$ cannot activate the item. Charging for the amount $`\delta_i/4`$ instead would allow a half-unit increase.

**Theorem 3 · Proposed classification**  Deciding whether the optimum is at most $`T`$ is NP-complete for both W-Con-Car$`(p)`$ and W-Con-Car$`(p,k)`$ with $`w_i=1/d_i`$, even with $`\Gamma=1`$. The selection size is part of the input.

**Membership in NP**  Check feasibility of the proposed vectors. Ignore unselected increases and maximize each activated one. Sort the selected $`y`$ items by decreasing $`d_i`$. Among supports of any given size the prefix has both least charge and greatest gain. The longest affordable prefix is optimal, including ties. Sums and comparisons use polynomially many bits since the product of the denominators has bit length bounded by their total lengths. □

## 07 · One reduction for both families

**Source**  Ask if exactly $`q`$ of some positive integers $`v_i`$ sum to $`B\ge1`$. From SUBSET SUM [8] with $`m\ge1`$ nonnegative integers $`a_i`$ and positive target $`b`$, take all $`a_i+1`$, append $`m`$ ones, and put $`q=m`$, $`B=b+m`$. Pad a solution with ones. Conversely subtract one per selected entry to recover a subset summing to $`b`$. Trivial targets can be decided directly.

**Construction**  Use one additional item, the anchor. Set

$$
W=1+\sum_i v_i,\quad D=W(B+1),\quad
\Gamma=\frac{W+B-1}{D},\quad p=q+1,\quad T=qD+B.
$$

For each original item take $`d_i=D/v_i`$ and $`c_i=D+v_i-d_i\ge0`$. Set $`d_\star=D/W=B+1`$ and $`c_\star=0`$.

In the single family set every $`C_i=T+1`$. A qualifying plan can use only uncertain choices. In the coupled family set every $`C_i=0`$. Any size-$`p`$ vector $`y`$ extends to $`x=y`$ at no extra cost, even for $`k=0`$.

### Why the anchor detects equality

All original increases fit together since they cost $`(W-1)/D`$. Choosing $`q+1`$ originals without the anchor therefore costs at least $`(q+1)D>T`$ in the worst case.

With the anchor, let $`S`$ be the sum of the $`q`$ selected original values. All selected increases fit exactly when $`S+W\le W+B-1`$, or $`S<B`$. Otherwise an attack including the anchor must forgo a larger deviation, since $`v_i<W`$ for every original. The adversary then takes every selected original and skips the anchor. The exact worst cost is

$$
qD+S+(B+1)\mathbf 1_{\{S<B\}}.
$$

It is at most $`T`$ precisely for $`S=B`$. Equality in the support constraint at $`S=B-1`$ matters.

**Normalize**  Multiply all $`C,c,d,T`$ by the constructed positive $`\Gamma`$. All reciprocal charges divide by $`\Gamma`$, so budget one permits exactly the same supports. Costs and threshold scale together. Each entry uses a constant number of products or ratios of polynomial-length integers. Together with membership this proves Theorem 3. □

The claim concerns binary rational inputs. It does not establish strong NP-hardness.

## 08 · Nearly identical deviations

**Proposition**  The same hardness persists with $`\Gamma=1`$, $`C_i=p+1`$ and positive dyadic data satisfying $`|c_i-1|<2^{-n}`$ and $`|d_i-p|<2^{-n}`$. The derived reciprocal charges can be general rationals.

**Proof**  Use the preceding padded source with $`n=2p`$, $`p=q`$ and $`1\le B\le\sum_i v_i`$, discarding trivial source cases. There is no anchor. Take the smallest powers of two $`W>\sum v_i`$ and $`N\ge p`$. Define

$$
U=2^n W,\quad A=8NWU,\quad h_i=(B-1/2-pv_i)/A,
$$

$$
d_i=p+h_i,\qquad c_i=1+v_i/U-h_i,\qquad
T=p^2+(B+1/2)/U.
$$

We have $`|h_i|<pW/A\le1/(8U)`$. Since $`v_i\le W-1`$, both proximity bounds follow. Denominator bit lengths are $`O(n+\log W)`$. Every support of fewer than $`p`$ items fits, as $`d_i>p-1`$.

For $`p`$ uncertain choices summing to $`S`$ in the source, expand the reciprocal charges over those choices exactly.

$$
\sum_i\frac1{p+h_i}
=1+\frac{S-B+1/2}{pA}+R,\qquad
R=\sum_i\frac{h_i^2}{p^2(p+h_i)}.
$$

Indeed $`1/(p+h)=1/p-h/p^2+h^2/(p^2(p+h))`$. Since $`d_i>p/2`$ and $`A\ge8pW^2`$, we obtain $`0\le R<2W^2/A^2\le 1/(4pA)`$. Hence all $`p`$ fit exactly for $`S<B`$.

A fixed choice in the single family allows all uncertain choices to fail. Each fully increased item costs $`p+1+v_i/U`$, so the total is at least $`p(p+1)>T`$. With all choices uncertain and $`S<B`$ the same bound holds. For $`S\ge B`$, the adversary omits one smallest deviation. The worst cost is

$$
p^2+S/U-\min_{i:y_i=1} h_i .
$$

Its distance from $`p^2+S/U`$ is less than $`1/(8U)`$, so precisely $`S=B`$ passes. In the coupled family add $`p(p+1)`$ to $`T`$ for the fixed choices and use $`x=y`$ to extend every $`y`$. □

Rounding all deviations to $`p`$ makes every size-$`p`$ support fit. Further work could ask how bounded precision changes this classification.

## 09 · A different price for failure

Now charge one unit per positive increase in the single family. Put $`a=\lfloor\Gamma\rfloor`$. The adversary can fully increase up to $`a`$ uncertain items. This covers continuous cardinality and the discrete endpoint model for $`d_i>0`$. If $`d_i=0`$ we charge nothing for that index, unlike literally counting $`\delta_i=d_i`$.

**Theorem 4**  For this version of Any-Car$`(p)`$, one can return an optimal plan in $`O(n\log n)`$ comparisons and arithmetic operations with $`O(n)`$ extra space. The bound assumes exact ordered arithmetic.

### From cost to score

Choose $`H\ge\max_i\{C_i,c_i+d_i\}`$. Set $`s_i=H-C_i`$, $`f_i=H-c_i`$, $`g_i=H-c_i-d_i`$. An item's fixed score is $`s_i`$. Its uncertain score falls from $`f_i`$ to $`g_i`$. For every attack the score plus cost is $`pH`$, so optimal worst cost equals $`pH-V_p`$, where $`V_p`$ is the maximum guaranteed score.

Write $`L_j`$ for the sum of the $`j`$ largest entries, padding nonnegative lists with zeros. For the losses $`d`$ on the selected uncertain items, the threshold argument in robust optimization [7] gives

$$
L_a(d)=\min_{t\ge0}\left(at+\sum_i(d_i-t)_+\right),\quad r_+=\max(0,r).
$$

Each selected loss contributes at most $`t`$ plus its excess. At the $`a`$th largest loss the larger entries and cutoff ties give equality. Use zero if all fit and the maximum loss or zero on an empty list if $`a=0`$.

**Proof of Theorem 4**  Subtract this minimum from the unattacked score. Maximization over plans and over $`t`$ commute. At fixed $`t`$ the uncertain contribution is $`f_i-(d_i-t)_+=\min(f_i,g_i+t)`$. Choose a mode independently per item, then retain the best $`p`$.

$$
w_i(t)=\max\{s_i,\min(f_i,g_i+t)\},\quad
V_p=\max_{t\ge0}\{L_p(w(t))-at\}.
$$

With $`h_i=\max(s_i,g_i)`$ the score is constant if $`f_i\le h_i`$. Otherwise it rises at slope one from time $`h_i-g_i`$ to $`f_i-g_i`$ and is flat before and after. Between consecutive switches the objective is a maximum of affine subset sums minus $`at`$, hence convex. Zero and the switch times suffice, since the final tail cannot increase.

## 10 · Why only a linear number of swaps?

The difficulty is that two items can trade rank between switch times. We can ignore those crossings until the next endpoint.

### Sweep in increasing time

For $`p=0`$ return the empty plan. Initialize all scores at $`h_i`$ and select the largest $`p`$. Maintain two heaps, one for the lowest selected flat and one for the highest rejected rise, keyed respectively by value and by intercept $`g_i`$. Track membership, slope and base per item. If the selected bases sum to $`S`$ and $`r`$ selected scores rise, evaluate $`S+(r-a)t`$ in constant time.

At zero and each distinct event time $`t`$, use the slopes from the preceding interval. While the best rejected rise strictly exceeds the weakest selected flat, swap them. Stop if either heap is empty. Apply the batch of slope switches, including any starts at zero. Each switch preserves value. Update the bases, membership and heap entries after each change. Record a maximizing time.

### Invariant and total work

At the previous endpoint every selected value dominated every outsider. Equal slopes keep their order. A rejected flat cannot overtake a selected rise. Only rejected rises can overtake selected flats.

Each incoming rise dominates the remaining rejected rises and is dominated by every already selected rise. Therefore a displaced flat is below every selected rise and no higher than the surviving selected flats. Previously rejected flats also remain below or tied with the new cutoff. Induction gives a top set when repairs end. Strict swaps suffice even with simultaneous ties.

Count selected flats. Initially there are $`p`$. Each swap consumes one. A rise starting cannot increase this count, and each of at most $`n`$ stops adds at most one. Thus at most $`p+n`$ swaps occur alongside at most $`2n`$ switches. Indexed heaps or lazy deletion with version tags use linear total entries. Sorting and heap work cost $`O(n\log n)`$ operations.

At the winning time reconstruct a top set with its maximizing modes. Its guarantee is at least the saved value by maximizing over $`t`$ for that plan, and at most $`V_p`$ by definition. This proves optimality and the bound. □

Theorem 1 of [6] gives $`O(\min\{np^2+n\log n,n^2\})`$. Our upper bound is asymptotically smaller when $`p^2/\log n\to\infty`$. This comparison concerns operation counts. It covers neither the coupled family nor reciprocal charges.

## 11 · How many replays are necessary?

A reviewer has two records of a call. One lacks a dispatch receipt. The other lacks a grant identifier. Both currently point to Ash. Which additional loss, applied to both, first makes the investigator return different answers?

### A reusable experiment

Freeze the incident, pipeline, configuration, clock and randomness. For a finite set $`D`$ of evidence domains let $`f:2^D\to\Sigma`$ be any deterministic answer after the indicated losses, with $`|\Sigma|\ge2`$. Abstention is an answer. Each counted query returns its label. Failed attempts fall outside the bound. Assign positive integer prices and write $`c(Z)`$ for their sum over $`Z`$.

Given a nonnegative integer budget $`B`$ and at least two distinct starting masks among $`X_1,\ldots,X_k`$, find a cheapest $`Z`$ with $`c(Z)\le B`$ such that some $`f(X_i\cup Z)\ne f(X_j\cup Z)`$, or certify none exists. Charge $`c(Z)`$ once for the shared intervention. Separately, count one observer call per new final mask $`T`$. A reply is reusable wherever $`T`$ recurs.

**Geometry**  Put $`U=\bigcup_i X_i`$. Define the context and access price

$$
w(T)=T\setminus U,\qquad
p(T)=\min_{i:X_i\subseteq T} c(T\setminus X_i)
$$

with an empty minimum equal to infinity. At threshold $`t`$ take vertices $`p(T)\le t`$. Join two if a common intervention costing at most $`t`$ produces them from two starts.

**Lemma**  Components are exactly the classes of equal context. Every vertex has a distinct neighbor at its access price.

**Proof**  Every edge preserves context. Represent $`T=X_i\cup Z`$ with $`Z=T\setminus X_i`$ at minimum price. If $`d\in Z\cap U`$, choose $`X_j`$ containing $`d`$. The same $`Z`$ reaches $`R=X_j\cup Z`$, which can also be reached for at most $`c(Z)-c(\{d\})`$. Hence $`R\ne T`$. Repeat with a cheapest representation of $`R`$. Strict descent ends at a root $`X_j\cup w(T)`$.

In each context all roots form a clique at cost $`c(w(T))`$, its lowest possible price. Distinct starts give distinct roots because the context is outside $`U`$. Thus every root has a neighbor too, and every step respected $`t`$. □

## 12 · The exact cost of a second look

Let $`V=\{T:p(T)\le B\}`$. Write $`S\subseteq V`$ for previously measured masks with consistent replies $`y_T`$. Define

$$
H=\min_{\substack{T,R\in S,\ w(T)=w(R)\\y_T\ne y_R}}
\max\{p(T),p(R)\},\qquad
Q=\{T\in V\setminus S:p(T)<H\}.
$$

Take $`H=\infty`$ when the set of conflicts is empty. For finite $`H`$, take a pair attaining it. Its endpoints are connected by price $`H`$, so some edge must disagree by then.

**Theorem 5**  Over all deterministic completions of the recorded replies, the exact worst-case number of additional calls is $`|Q|`$. This includes producing a cheapest intervention and its two measured answers, or certifying agreement throughout the budget.

**Lower bound**  Keep every recorded reply. In each context give all unmeasured vertices the earliest measured reply by access price, breaking ties consistently. Use a default label if none was measured. Below $`H`$ every component is constant. If $`H`$ is finite, the recorded conflict forces disagreement at $`H`$.

Run any exact strategy on this completion. If it skips some $`T\in Q`$, change only that reply to another label. The transcript stays identical, yet a neighbor at price $`p(T)`$ retains the old label. No cheaper intervention reaches $`T`$. The first disagreement is now $`p(T)<H`$. This contradiction forces every call in $`Q`$ on the same run.

**Upper bound**  Read $`Q`$. Every affordable comparison cheaper than $`H`$ is now known. Return a cheapest disagreement there if one exists. If $`H=\infty`$ this exhausts the budget. Otherwise take a measured conflicting pair realizing $`H`$.

If its context costs $`H`$, both vertices are roots and that context directly witnesses disagreement. If it costs less, all cheaper vertices there agree by connectivity. A measured endpoint at $`H`$ must differ from that common label. Its strictly cheaper neighbor from the lemma supplies a measured witness. No extra call at $`H`$ is needed. □

Identical starts need zero calls. With two disjoint 12-domain starts covering 24 unit-price domains, full budget and no history, $`2^{24}`$ interventions yield just $`2^{12}+2^{12}-1=8{,}191`$ final masks. The count can still be exponential. This theorem measures calls, independently of the computation needed to find them.

## 13 · What the checks establish

The original PDF uses [v0.1.0](https://github.com/somoore/The-Alias-Problem/tree/v0.1.0) and Lean 4.19.0. For the current checkout, use Lean 4.37.1, Make and Python 3.10 or later. Run this from the repository root.

~~~sh
make verify
~~~

See the [proof index](../RESEARCH.md) for the scope of each check.

**Receipts**  Use `lean --run proofs/Alias.lean model.txt` for a custom model. Try two lines, `1 2 0 11` and `1 2 1 11`. Use spaces, 1 to 64 rows and 1 to 32 fields per row with equal widths. The file limit is 64 KiB. Theorems 1 and 2 and the binary solver are checked on typed inputs. Parsing and display are outside these proofs.

**A · Reciprocal weights**  In `Anchor.lean`, `from_subset_sum` checks padding, the integer form of the unit-budget support problem and both decision families. `maximum` checks attainability. NP membership, source hardness, the continuous endpoint argument, bit complexity and the second construction are paper arguments.

**B · Sweep**  In `Sweep.lean`, `threshold` checks the loss identity on natural numbers. Other results check clipping, interval bounds, local exchanges and the $`p+n`$ bound for the modeled events. The paper proves the rational case and runtime. The heap code is tested separately.

**C · Replay**  In `Replay.lean`, `upper_bound` checks that the observations suffice for a witness. The theorem `exact_certificate` gives a completion on which every sufficient query set contains all required inputs. Prices strictly increase under proper inclusion. Lean uses $`B+1`$ for infinity. Finite counting and the adaptive transcript argument are paper corollaries.

**Finite checks**  The rational check tests 22,560 normalized decisions after eliminating fixed choices. A separate grid tests both full families on 2,774 source instances per construction. Exhaustive comparisons cover 29,162 sweep cases and 34,749 partial replay transcripts. Passing these checks cannot establish a general theorem.

This independent preview uses synthetic examples only. AI assisted with writing, proofs and code. No external peer review or claim of priority is implied.

## 14 · What would change the answer?

### Three experiments worth sharing

**1 · Timing**  Zero-error coding [1,5] and signed graphs [2] give the underlying tools. Work on delegation [3] and agent origins [4] motivates testing them here. Publish paired traces with identical candidate sets and different dispatch visibility. Can a proposed receipt still separate every pair of conflicting histories?

**2 · Evidence value**  A useful benchmark would collect pairs of grants that differ in exactly one permission. Score each observation by the pairs it separates. If two records always separate the same pair, adding their counts double-counts that benefit. Compare the additive sweep to explicit coverage on these cases. The hardness result concerns a particular support price and gives no general hardness claim for attribution.

**3 · Replay**  On frozen agent traces, compare replay counts before and after recording a grant choice. Publish the initial transcript and the cheapest intervention changing the answer. Check attribution against separately known dispatches. A pipeline that always names the same wrong agent is perfectly stable under replay.

**Invitation**  I would like to hear about a smaller counterexample, an earlier proof, or a real delegation rule that breaks one of these assumptions. Each would change what we should ask a system to record.

### References

[1]  H. S. Witsenhausen (1976). [The zero-error side information problem and chromatic numbers (Corresp.)](https://ieeexplore.ieee.org/document/1055607/). IEEE Trans. Information Theory 22(5), 592–593.

[2] F. Harary (1953–54). [On the notion of balance of a signed graph](https://doi.org/10.1307/mmj/1028989917). Michigan Mathematical Journal 2, 143–146.

[3] A. Mishra and K. Sharad (2026). [Observability for Delegated Execution in Agentic AI Systems](https://arxiv.org/abs/2606.09692). Preprint, arXiv 2606.09692.

[4] Z. Geradts (2026). [When Agent Records Cannot Identify an Origin: Observational Equivalence, Evidence Dependency and Evaluative Reporting in Multi-Agent Incident Forensics](https://arxiv.org/abs/2612.35142). Preprint, arXiv 2612.35142.

[5] N. Charpenay, M. Le Treust and A. Roumy (2024). [Side Information Design in Zero-Error Coding for Computing](https://doi.org/10.3390/e26040338). Entropy 26(4), 338.

[6] A. Lhomme, N. Brauner, E. Gurevsky, M. Y. Kovalyov and E. Pesch (2026). [Robust single-stage selection problems with budgeted uncertainty](https://doi.org/10.1016/j.tcs.2026.116269). Theoretical Computer Science 1087, 116269. [Author copy](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf), Theorem 1, Section 5 and Table 1.

[7] D. Bertsimas and M. Sim (2003). [Robust discrete optimization and network flows](https://doi.org/10.1007/s10107-003-0396-4). Mathematical Programming 98, 49–71.

[8] Cornell CS 4820 (2018). [Subset Sum is NP-complete](https://www.cs.cornell.edu/courses/cs4820/2018fa/lectures/subset_sum.pdf). Lecture notes, October 29.
