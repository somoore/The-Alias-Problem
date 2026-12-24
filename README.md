<p align="center">
  <img src="assets/banner.webp" width="640" alt="The Alias Problem">
</p>

## Agent identity and delegated authority

Agent identity distinguishes one running instance of an AI agent from another, even when they share the same model, credentials or permissions.

This presents a challenge for security researchers and incident responders. When multiple agents operate on behalf of a person, an audit log may identify the account responsible for an action while leaving the actual caller, the authority it exercised and the extent of its activity unresolved.

My research explores how mathematics and formal verification can help establish these relationships. I study when existing evidence is sufficient to identify an agent, when attribution is impossible and what additional evidence would make it possible.

The techniques presented here are deterministic and require no language model inference.

The broader goal is to develop formally verifiable methods for tracing delegated authority from a person to an agent and ultimately to the resources it accesses or changes.

## Identifying the caller

In [The Alias Problem](paper/paper.md), I study one request. I assume a trusted gateway knows which worker called, even if the service sees only a shared account. How the gateway establishes that identity is a separate problem.

The gateway attaches a receipt $`f(h)`$ at dispatch, before it knows which audit report will survive. Let $`a(h)`$ be the caller in history $`h`$. [Attribution is unique](proofs/Alias.lean#L11) exactly when the following holds for **every pair of histories that can leave the same report**.

```math
f(h)=f(k)\Rightarrow a(h)=a(k)
```

Two different callers who can leave the same report and receipt are *aliases*. One such pair is enough to show where a logging scheme can fail.

### What to record

The gateway’s list can contain any two of $`n\ge 2`$ agents in either order. Either agent can call. The [minimum number of bits](paper/paper.md#theorem-1) in a fixed-length receipt depends on what the investigator sees later.

```math
b_{\mathrm{shared}}=1,\quad b_{\mathrm{drift}}=\lceil\log_2 n\rceil
```

**Shared.** Both sides see the same ordered pair. One bit tells the investigator whether the first or second agent called.

**Unrestricted drift.** The log can show any pair containing the caller. Each agent needs a distinct code. With 1,024 agents, that takes ten bits, even though the log still names just two.

### Identifying the grant

Suppose I give an agent access to a file for a support case. A scheduled job gives it the same access. Knowing which agent read the file still leaves two possible grants.

If both choices look identical to the gateway and leave the same log, [a longer receipt cannot help](paper/paper.md#05--identifying-the-grant).

I’d record the grant where it’s chosen and bind it to the session and request. For a [chain of delegations](paper/paper.md#08--which-grant-records-suffice), I check which records distinguish the possible grant choices.

### A local example

I reversed the order in which two workers read the same file through a shared [Model Context Protocol (MCP) client](experiments/mcp/README.md). The service recorded the same two reads in both runs. A gateway that kept the dispatch roster and one bit per request identified both callers.

## Check the results

The [Lean checker](proofs/Alias.lean) uses [graph coloring](paper/paper.md#related-work) to find a one-bit receipt rule or prove none exists for the supplied model.

Run `lean --run proofs/Alias.lean` with Lean 4.37.1 to try the [three-agent example](paper/paper.md#02--the-three-agent-obstruction).

<details>
<summary>Try your own model</summary>

Save one [possible history](paper/paper.md#04--from-rows-to-a-checked-receipt) per row in `model.txt`. Each row lists two agent IDs, the caller’s slot (0 for first, 1 for second) and a report number.

```text
1 2 0 11
2 3 0 11
2 3 0 12
3 1 0 12
3 1 0 13
1 2 0 13
```

Run `lean --run proofs/Alias.lean model.txt`. Try just the first two rows, then all six. The first two defeat the slot bit. All six together rule out every one-bit code.

For the [separate SMT example](paper/paper.md#testing-one-model), run `z3 experiments/identity.smt2`.

</details>

Run [`make verify`](RESEARCH.md#reproduction) for the proofs and mathematical experiments. Run [`make case-study`](experiments/mcp/README.md) for the local MCP test.

### Other working papers

- [Investigation Replay](paper/replay.md) studies how missing records can change an investigation’s conclusions and how many checks it takes to detect a disagreement.
- [Robust Selection](paper/selection.md) addresses two separate questions in combinatorial optimization left open by Lhomme et al.

[Research contributions](RESEARCH.md) · [Proof index](RESEARCH.md#theorem-to-proof-index) · [Citation](CITATION.cff) · [MIT license](LICENSE)

---

Scott Moore · Security researcher<br>
Working papers awaiting peer review
