# The Alias Problem

*AI agent identity under delegated authority*

**Scott Moore** · Security researcher<br>
Version 0.2.2 · 23 December 2026<br>
Working paper awaiting peer review

[PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Proof index](RESEARCH.md#agent-identity-proofs)

The audit log says I read a file. Two agents were using my account. Which one sent the request, and which grant did it use?

## Abstract

A trusted broker issues a receipt before it knows which audit report will survive. In my three-agent example, every report names two possible callers. The conflicts between broker inputs form a triangle, so the smallest receipt alphabet has three symbols.

I use zero-error coding to test when one bit suffices. If each roster has a report compatible with either slot, the test reduces to parity constraints on roster order. Given a table of report patterns, my Lean solver constructs a one-bit rule or determines that none exists.

**Keywords** · Agent identity, zero-error coding, side information, graph coloring

### A small example

The broker sees the caller and its slot. The reviewer sees a report number.

If both sides keep the same order, one bit selects a caller from each row.

| Report | Bit 0 | Bit 1 |
| --- | --- | --- |
| 11 | Ash | Bea |
| 12 | Bea | Cy |
| 13 | Cy | Ash |

Suppose Ash sends the request from slot zero of the first pair, but the reviewer sees report 13. Bit 0 now points to Cy. Section 2 gives three such changes that defeat every one-bit rule.

### What is measured

Two histories are aliases if they can yield the same report with different callers. I count extra bits in a fixed-length receipt for one request. The broker must already know the caller and bind the receipt to that request. The count excludes the roster, authentication, integrity and delivery.

Here an agent ID names a distinct running instance known to the broker. An account, model name or permitted role can be shared by several instances.

## 01 · The same names, different costs

Let $`A`$ have $`n\ge 2`$ agents. A history $`h=((u,v),s)`$ has distinct agents $`u,v`$ and slot $`s\in\{0,1\}`$. The sender $`a(h)`$ is $`u`$ in slot zero and $`v`$ in slot one. All ordered pairs and both slots are possible.

A broker sees $`h`$ and emits a deterministic symbol $`f(h)`$ before learning which report $`z`$ will survive.

Write $`\mathcal R(h)`$ for the allowed reports. The report alone gives the candidate set

```math
\mathcal C(z)=\{a(h):z\in\mathcal R(h)\}.
```

If two histories share a possible report $`z\in\mathcal R(h)\cap\mathcal R(k)`$, identification requires

```math
f(h)=f(k)\Rightarrow a(h)=a(k).
```

This is a zero-error demand on feasible observations. An impossible observation warrants a model check. It identifies nobody.

### Theorem 1

Consider two rules for the same broker inputs.

- Under **agreement**, the only report is $`(u,v)`$.
- Under **unrestricted drift**, any ordered pair of distinct agents containing $`a(h)`$ can be reported.

In both models $`\mathcal C((i,j))=\{i,j\}`$ for every $`i\ne j`$. Yet the minimum receipt alphabet sizes are respectively $`2`$ and $`n`$.

**Proof.** Neither rule permits an outside caller. Both slots of the reported pair supply the two named callers in either system.

Under agreement the slot suffices. A constant fails on the two slots of one pair.

Under drift choose one broker input $`h_i`$ for each caller $`i`$, for example slot zero with any distinct partner. For any $`i\ne j`$, the report $`(i,j)`$ can arise from both $`h_i`$ and $`h_j`$. Hence $`f(h_i)\ne f(h_j)`$. These $`n`$ distinct symbols are necessary. This is the complete graph case of Witsenhausen's coloring argument [1]. Sending the caller's index attains the bound. □

**Implication.** The extra payload can grow from 1 to $`\lceil\log_2 n\rceil`$ bits with no change in any displayed candidate set. For a million agents that is 20 bits. Partial drift requires its own analysis.

**Corollary.** A fixed badge that depends only on the agent must also be unique under agreement. Any two agents could appear together. Encoding the slot in one bit lets the issuer exploit the pair.

**Lean** · `roster_candidates`, `same_candidates`, `slot_works`, `no_constant`, `stable_iff`, `alias_gap`, `receipt_bits`

## 02 · The three-agent obstruction

In the three-agent example, the six original broker inputs each emit their own roster report. Add only three possibilities.

- Slot zero of $`(\text{Ash},\text{Bea})`$ can also yield 13.
- Slot zero of $`(\text{Bea},\text{Cy})`$ can also yield 11.
- Slot zero of $`(\text{Cy},\text{Ash})`$ can also yield 12.

Both slots of every original pair remain possible. Each report still identifies exactly the same two candidates.

| Slot zero | Possible reports |
|---|---|
| Ash | 11, 13 |
| Bea | 11, 12 |
| Cy | 12, 13 |

Each pair of rows shares a report. No report is shared by all three.

Ash and Bea need different symbols for report 11. So do Bea and Cy for 12, and Cy and Ash for 13. These three constraints form a triangle. Two symbols cannot work, even if the broker can use both the roster and the slot. Sending the name uses exactly three.

### Why a single report misses the problem

After observing 11 a reviewer could ask a broker that still remembers the call whether Ash sent it. A trusted reply would need one bit.

But a receipt at dispatch must work for all possible later reports. The broker cannot change the message on learning whether 11 or 13 survived. The timing of the question changes the answer.

### Falsification test

Run the uncertain example, then delete the three additional possibilities. Keep the same report names. The one-bit verdict changes while each report still names exactly two possible callers.

A concrete test for a broker is to resolve a recorded delegation twice, first against its immutable dispatch roster and then against a reconstructed roster. Check which pairs of issuer inputs now share a possible report.

**Lean** · `triangle`, `exact_candidates`, `uncertain_impossible`

## 03 · Conditions for a one-bit receipt

For a general history $`h`$, let $`x(h)`$ be everything the broker is permitted to use and $`a(h)`$ the identity we want. Several histories can share an input. Join two inputs $`x,y`$ if some corresponding histories have distinct callers and a common feasible report. Allow loops.

### Theorem 2

A function $`g`$ on broker inputs identifies the caller exactly when it assigns different symbols to the endpoints of each edge.

**Proof.** An edge with equal symbols exhibits a report and a symbol compatible with different callers. Conversely, every identification failure supplies two such histories and therefore an edge with equal symbols. □

A loop rules out any alphabet. Otherwise, for a finite nonempty graph the smallest alphabet has size equal to its chromatic number. A single bit suffices exactly when the graph is bipartite. Zero bits suffice when no edges exist. Two histories with the same caller add no constraint.

### A condition on roster order

Suppose the broker input is $`(r,s)`$, a roster and slot. For every roster, some report admits both slots with distinct callers. Every successful binary code must then take opposite values within each roster. Set $`b_r=g(r,0)`$. Necessarily

```math
g(r,s)=s\oplus b_r.
```

For an edge from $`(r,s)`$ to $`(t,u)`$ the precise condition becomes

```math
b_r\oplus b_t=1\oplus s\oplus u.
```

A consistent assignment gives a valid code by substitution.

On the multigraph of rosters with one edge per constraint, summing the right sides by XOR around every closed walk must give zero. This is Harary's balance condition [2]. Necessity follows by cancellation.

For sufficiency pick one bit per component and propagate it along paths. The closed-walk condition makes the result path independent.

If a broker can use opposite orders for the same pair and the reviewer cannot distinguish the order, the raw slot fails. In this isolated example, flipping the convention for one order restores identification. The executable solver works on inputs directly, so it also handles missing local edges.

**Lean** · `coloring`, `orientations`. The closed-walk interpretation is a paper corollary. The verified solver uses elimination.

## 04 · From rows to a checked receipt

A row gives two distinct agent IDs, the actual slot and one or more report fields. A fixed value constrains a field. A star allows any natural number. Each row describes one allowed pattern and repeated inputs describe a union of possibilities.

Dependencies between fields must be encoded explicitly. Treating two correlated readings as independent wildcards can add impossible reports.

### Overlap lemma

Two rows admit a common report exactly when no field is fixed to distinct values on both. For each field use the first fixed value, then the second, or zero if neither is fixed. This constructs a shared report. Conversely a shared report must agree with every fixed value. □

### Solver invariant

The solver keeps a free component name $`p_v`$ and phase $`d_v`$ for each input $`v`$. After processing an edge set, its valid bit assignments are exactly

```math
g(v)=F(p_v)\oplus d_v
```

for arbitrary Boolean $`F`$. Initially each vertex names itself and every phase is zero.

For an edge inside a component, equal phases are impossible and unequal phases require no change. Between components, the edge fixes the XOR of their two free bits. Substitute one name in terms of the other throughout its component.

Every solution admits this substitution and every resulting assignment satisfies the new edge. Induction proves both directions. Setting every remaining free bit to zero recovers one solution.

### Bounds

With constant-time field access and ID comparisons, $`m`$ rows of $`k`$ fields take $`O(m^2 k)`$ comparisons to generate pairs.

The solver stores the edges. Its functional table chains at most $`v-1`$ successful joins for $`v`$ inputs, so the constraint phase uses $`O((e+v)v)`$ elementary operations for $`e`$ listed edges. A queue-based two-coloring could use $`O(e+v)`$ after graph construction.

### Verified behavior

The Lean solver represents every solution through its free bits, reports impossibility exactly when no bit works, and produces a code accepted by the pair check. When a trial code fails, the checker returns two callers and a shared report.

**Lean** · `overlap_iff`, `witness_correct`, `check_correct`, `solve_correct`, `edge_iff`, `synthesis`, `impossible`, `compiled_passes`

## 05 · Identifying the grant

I give Ash permission to read a file for a support case. A scheduled job gives Ash a second grant to read that same file. Both grants are valid at noon. The service records one successful read at noon under the shared credential. A trusted dispatch receipt identifies Ash. Both grants still fit the record.

The visible record in both histories is `Ash, read, noon`.

| History | Grant used |
| --- | --- |
| $`h`$ | Support case |
| $`k`$ | Scheduled job |

Assume each call exercises exactly one grant. Let $`a(h)`$ be the dispatcher and $`b(h)`$ the grant used. On these histories $`a`$ is constant and $`b`$ varies. If the issuer sees the same input in both, the graph of Theorem 2 has a loop for $`b`$. Even an arbitrarily long message computed from that input leaves both grants possible.

### Recording the choice

Move the observation to the decision point that selects the grant. Suppose it can bind the actual choice to this request and both parties know the same ordered pair of grants. One bit now identifies the grant. Simply listing all valid grants still produces the same report in both histories.

This is an application of Theorem 2 with a different target. In a system that combines permissions, the target could instead be a set of grants. Authorization under a policy, an observed choice of grant, and a person's intent each require their own definition and evidence.

### What to record

For each tool call, retain the request ID and an authenticated binding to the dispatching instance. If the grant matters, bind the selected grant at the authorization decision. Reconstructing the current permissions later can lose that choice.

**Lean** · `hidden_grant`

## 06 · Verification and prior work

A language model can rank likely callers. If two callers leave identical logs, the logs alone cannot guarantee a correct answer.

### Testing one model

I ask an SMT solver whether two callers can leave the same record. A satisfying assignment shows an ambiguity. An unsatisfiable result rules it out within that model.

Run `z3 experiments/identity.smt2` from the [repository root](https://github.com/somoore/The-Alias-Problem).

A shared roster admits a collision (`sat`). Adding the slot rules it out (`unsat`). Drift restores it (`sat`). The triangle in Section 2 admits no binary coloring (`unsat`).

Run `make verify` to check the bit bounds, the hidden grant example and the binary solver. Lean starts with typed rows. Parsing and runtime are outside these proofs.

### Related work

The graph and parity tests come from zero-error coding [1,5] and signed graphs [2]. With one history per caller, drift gives the classical one-way list problem [6]. Every two callers can share a report.

Mishra and Sharad [3] study missing delegation records. Geradts [4] separates an executor from an origin.

## Conclusion

A list of two names tells me how many callers fit the log. It does not tell me whether a slot bit will identify the caller. That depends on what the broker and reviewer both know. If the broker never sees which grant was used, I need a record from the point where the grant was chosen.

## References

**[1]** H. S. Witsenhausen (1976). [The zero-error side information problem and chromatic numbers (Corresp.)](https://ieeexplore.ieee.org/document/1055607/). IEEE Trans. Information Theory 22(5), 592–593.

**[2]** F. Harary (1953–54). [On the notion of balance of a signed graph](https://doi.org/10.1307/mmj/1028989917). Michigan Mathematical Journal 2, 143–146.

**[3]** A. Mishra and K. Sharad (2026). [Observability for Delegated Execution in Agentic AI Systems](https://arxiv.org/abs/2606.09692). Preprint, arXiv 2606.09692.

**[4]** Z. Geradts (2026). [When Agent Records Cannot Identify an Origin: Observational Equivalence, Evidence Dependency and Evaluative Reporting in Multi-Agent Incident Forensics](https://arxiv.org/abs/2612.35142). Preprint, arXiv 2612.35142.

**[5]** N. Charpenay, M. Le Treust and A. Roumy (2024). [Side Information Design in Zero-Error Coding for Computing](https://doi.org/10.3390/e26040338). Entropy 26(4), 338.

**[6]** J. Briët et al. (2015). [Round Elimination in Exact Communication Complexity](https://doi.org/10.4230/LIPIcs.TQC.2015.206). TQC, 206–225.
