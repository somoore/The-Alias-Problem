# The Alias Problem

*Identifying the caller and grants behind one request*

**Scott Moore** · Security researcher<br>
Version 0.3.0 · 23 December 2026<br>
Working paper awaiting peer review

[PDF](paper.pdf) · [LaTeX](paper/paper.tex) · [Proof index](RESEARCH.md#agent-identity-proofs)

A service can log a file read under my account even when the gateway knows which of my agents sent the request.

## Abstract

I study what a gateway must record before it knows which audit report will survive. With three agents, each report can name two possible callers while the receipt still needs three symbols. I use zero-error coding to derive a parity test and a Lean checker for one-bit receipts.

In a local Model Context Protocol (MCP) experiment, reversing the callers left the same service log. For a fixed delegation path, I also characterize which records distinguish the grants used along it.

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

Bind the dispatching instance to the session and request ID in an authenticated record. If the grant matters, record the choice at the authorization decision. Reconstructing the current permissions later can lose that choice.

**Lean** · `hidden_grant`

## 06 · Threat model and instance lifetime

I want to identify the running instance that sent one request. The local gateway acts as the broker. A shared account can hide the caller from a service even when the gateway knows which worker sent the request. How the gateway first establishes that identity is a separate problem.

### Where the identity comes from

In the experiment, one instance is one worker process for the lifetime of a private channel assigned by its launcher. The launcher records which worker owns each channel. A model name, role or account can outlive many such processes.

A child process, a new sub-agent and a restored copy each need a fresh binding if investigators must distinguish them. A paused process may retain its identity while it retains exclusive control of its channel. A fork that inherits the same channel breaks that assumption.

### What can go wrong

A worker can lie about its name in a tool argument. The gateway uses the channel owner instead. If another worker can write on that channel, or if the gateway records the wrong owner, the receipt can point to the wrong instance. A compromised worker can also act without the consent of the person who authorized it.

I assume a trusted launcher and gateway, an accurate service record and a fresh receipt bound to the correct request. The report may vary within the specified model. Forged receipts, replay across sessions and loss of the receipt itself require additional safeguards.

**Limit.** If two different callers look identical to the gateway and can leave the same report, Theorem 2 gives a loop. More bits from that gateway cannot help. The system needs an observation that distinguishes them before their requests merge.

## 07 · A shared MCP client

I ran three workers under one operating system account. Each sent the same file read over its own pipe to a gateway. The gateway used one Model Context Protocol (MCP) client per session to call a local service over standard input and output [7]. The service wrote the fixed label `shared-demo`. No credential exchange took place.

### What I observed

I used the ordered pairs (1, 2), (2, 3) and (3, 1). For each pair I ran two fresh sessions with the workers calling in opposite orders. The first pair produced these records. The worker order comes from the test driver and is hidden from the service.

| Trial | Callers | IDs |
| --- | --- | --- |
| A | 1, 2 | 2, 3 |
| B | 2, 1 | 2, 3 |

In both trials, the service recorded two reads of `note.txt`.

The service rows and parsed `tools/call` requests matched across all six sessions. For request 2, the caller could be any of three workers. The launcher schedule supplied the answers for comparison. Timing and process metadata were excluded.

Within each session I joined receipts to reads by request ID. Both the worker ID alone and the original ordered pair plus a slot bit recovered all 12 callers. The join rejected missing and duplicate receipts. Without session boundaries, swapping the receipts from B into A reversed both answers without a warning.

### What I modeled

If worker 2 calls first from slot zero of (2, 3) and a later lookup returns (1, 2), the same slot now points to worker 1. The roster belongs to the gateway. MCP supplies no such lookup in this experiment.

For each first read I let the investigator keep the original pair. Eight of 64 possible one-bit rules worked. I then allowed a caller in slot zero to appear in either pair containing it. The six slot-zero rows gave the triangle in Section 2. No bit worked on those rows or on the nine-row union. Three symbols sufficed.

Run [`make case-study`](experiments/mcp/README.md) with the Python MCP SDK 1.29.0 and Lean 4.37.1. Roster changes are hypothetical. These trials give no estimate of how often this occurs in practice.

## 08 · Which grant records suffice?

Suppose a person authorizes an agent to delegate a file read to a worker. The agent can use a support grant or a scheduled-job grant. Both choices produce the same actor list and file read.

The first grant allows delegation of the read in both histories. Only the second grant varies.

| History | Grant used | Bits |
| --- | --- | --- |
| $`h`$ | Support | 0, 0 |
| $`k`$ | Scheduled | 0, 1 |

Here the first bit is constant. Among these two fields, keeping the second is necessary and sufficient. No function of the three actor names can recover it.

### A criterion for any fixed number of hops

Each history has an ordered actor list $`A(h)`$, one selected grant per hop in a vector $`G(h)`$ and a record $`m_i(h)`$ at each hop $`i`$. The reviewer knows the actor list, a feasible report and the indexed records for a fixed set $`S`$ of hops. I assume the records are trusted and bound to this request.

Consider every pair of histories with identical actors, a common feasible report and different grant vectors. For each pair, let $`D(h,k)`$ be the set of hops $`i`$ where $`m_i(h)\ne m_i(k)`$.

**Proposition.** The retained records identify the grant vector exactly when $`S\cap D(h,k)\ne\varnothing`$ for every such pair.

If a pair escapes this test, its retained records agree, so the reviewer cannot tell the grant vectors apart. Conversely, any ambiguity gives such a pair. This proves both directions.

If each hop identifies its own grant, keeping all of them suffices. One record may also reveal a choice made elsewhere. The criterion tests uniqueness. It leaves the validity of the grants and any limits on redelegation to the policy system.

**Lean** · `hidden_hop`, `compose`, `selected_iff`, `actors_alone_fail`, `keep_second_iff`, `second_bit_suffices`

## 09 · What the evidence establishes

### Related work

Witsenhausen [1] and work on computing with side information [5,8] supply the coloring argument. Theorem 1 uses its complete-graph case and the list problem [6]. Theorem 2 allows the issuer to see less than the history, so conflicts may include loops. The parity test uses signed graph balance [2].

Etalle et al. [9] study the traces compatible with a log. Geradts [4] defines possible origins using observational equivalence. I use the same uniqueness principle. Here one history can produce several reports. Sharing a possible report need not be transitive. A receipt must work before the report is known.

Chan et al. [10] discuss instance identifiers. South et al. [11] propose authenticated delegation. Mishra and Sharad [3] already bind actions to delegation at execution time. Pan and Wang [12] examine which read supplied a reply under sharing and caching. My experiment isolates the caller of a serial request.

NIST [13] and the OAuth working group [14] address agent identity and authorization. RFC 8693 [15] treats prior actors in nested `act` claims as informational for access control. An individual draft explores actor chains [16]. Section 8 tests whether the retained fields distinguish selected grants. It does not evaluate a protocol.

Accountability research also considers blame and fault detection [17,18]. Identifying the caller alone settles neither issue.

### Testing one model

Run `z3 experiments/identity.smt2`. A roster alone permits a collision. The slot excludes it under shared order. Drift permits it again. The triangle has no binary coloring. Run `make verify` for the Lean results. The proofs start at typed inputs and exclude the parser, SDK and transport.

**Conclusion.** A slot bit works when the reviewer retains the dispatch order. A later roster can leave just two names and still defeat every one-bit rule. Grant attribution requires evidence that separates the actual choices.

## 10 · References

**[1]** H. S. Witsenhausen (1976). [The zero-error side information problem and chromatic numbers (Corresp.)](https://ieeexplore.ieee.org/document/1055607/). IEEE Trans. Information Theory 22(5), 592–593.

**[2]** F. Harary (1953–54). [On the notion of balance of a signed graph](https://doi.org/10.1307/mmj/1028989917). Michigan Mathematical Journal 2, 143–146.

**[3]** A. Mishra and K. Sharad (2026). [Observability for Delegated Execution in Agentic AI Systems](https://arxiv.org/abs/2606.09692). Preprint, arXiv 2606.09692.

**[4]** Z. Geradts (2026). [When Agent Records Cannot Identify an Origin: Observational Equivalence, Evidence Dependency and Evaluative Reporting in Multi-Agent Incident Forensics](https://arxiv.org/abs/2612.35142). Preprint, arXiv 2612.35142.

**[5]** N. Charpenay, M. Le Treust and A. Roumy (2024). [Side Information Design in Zero-Error Coding for Computing](https://doi.org/10.3390/e26040338). Entropy 26(4), 338.

**[6]** J. Briët et al. (2015). [Round Elimination in Exact Communication Complexity](https://doi.org/10.4230/LIPIcs.TQC.2015.206). TQC, 206–225.

**[7]** MCP contributors (2025). [Model Context Protocol. Base protocol and request IDs](https://modelcontextprotocol.io/specification/2025-11-25/basic). Specification of 25 November. [Transports](https://modelcontextprotocol.io/specification/2025-11-25/basic/transports).

**[8]** V. Doshi, D. Shah, M. Médard and M. Effros (2010). [Functional Compression Through Graph Coloring](https://www.mit.edu/~medard/2010papers/funccomp.pdf). IEEE Transactions on Information Theory.

**[9]** S. Etalle, F. Massacci and A. Yautsiukhin (2007). [The Meaning of Logs](https://ris.utwente.nl/ws/files/5104016/Ettalle07meaning.pdf).

**[10]** A. Chan et al. (2024). [IDs for AI Systems](https://arxiv.org/abs/2406.12137). arXiv 2406.12137.

**[11]** T. South et al. (2025). [Position: AI Agents Need Authenticated Delegation](https://proceedings.mlr.press/v267/south25a.html). ICML, PMLR 267, 82211–82231.

**[12]** J. Pan and W. Wang (2026). [Which Read Supplied That Reply? Auditing Shared and Cached MCP Work](https://arxiv.org/abs/2612.04590). Preprint, arXiv 2612.04590.

**[13]** NIST NCCoE (2026). [Accelerating the Adoption of Software and Artificial Intelligence Agent Identity and Authorization](https://csrc.nist.gov/pubs/other/2026/02/05/accelerating-the-adoption-of-software-and-ai-agent/ipd). Concept paper, 5 February.

**[14]** IETF (2026). [Web Authorization Protocol (OAuth)](https://datatracker.ietf.org/wg/oauth/charter/). Working group charter.

**[15]** B. Campbell et al. (2020). [OAuth 2.0 Token Exchange](https://www.rfc-editor.org/rfc/rfc8693.html#section-4.1). RFC 8693, Section 4.1.

**[16]** A. Prasad et al. (2026). [OAuth Actor Chain: Protocol and Interoperability](https://datatracker.ietf.org/doc/html/draft-mw-oauth-actor-chain-03). Individual Internet-Draft, revision 03.

**[17]** R. Küsters, T. Truderung and A. Vogt (2010). [Accountability: Definition and Relationship to Verifiability](https://publ.sec.uni-stuttgart.de/KuestersTruderungVogt-CCS-2010.pdf). ACM CCS.

**[18]** A. Haeberlen, P. Kuznetsov and P. Druschel (2007). [PeerReview: Practical Accountability for Distributed Systems](https://haeberlen.cis.upenn.edu/papers/peerreview-sosp2007.pdf). ACM SOSP.
