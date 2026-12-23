![The Alias Problem](assets/banner.webp)

If two agents use my credentials to call the same tool, what would I have to log to prove which one made the call?

I kept coming back to one case. The audit log narrows the call down to two agents. Is one extra bit enough?

[Paper](paper/paper.md) · [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/paper.pdf) · [Proof index and related work](RESEARCH.md)

## Two candidates, one bit?

Suppose a broker sees an ordered pair of agents and knows which one sent the request. It records a receipt before it knows which report will survive. There are $n \ge 2$ agents, and every ordered pair of distinct agents is possible.

If the reviewer sees the same ordered pair, the broker can record the caller’s slot. Now allow the report to change to any ordered pair containing the caller. Either way, a report $(i,j)$ leaves exactly the same two candidates.

Let $b$ be the minimum number of extra bits in a fixed-length receipt that always identifies the caller. [Theorem 1](proofs/Alias.lean#L103) gives

```math
b_{\mathrm{fixed}}=1,\qquad
b_{\mathrm{drift}}=\lceil\log_2 n\rceil.
```

Here’s why the second case needs that many bits. Pick one dispatch for each caller. For any two callers $i$ and $j$, both dispatches could produce the report $(i,j)$. Their receipts must differ. That holds for every pair, so the broker needs at least $n$ distinct symbols. Sending the caller’s index attains the bound.

This counts only the payload. I assume the broker knows who called and the receipt is already bound to the right request. Even if I know who called, I may still have [two possible grants](paper/paper.md#05--whose-authority-did-ash-use).

## The general case

For a history $h$, write $x(h)$ for what the broker sees, $a(h)$ for the caller and $R(h)$ for the possible reports. Two histories conflict when

```math
a(h)\ne a(k) \quad\text{and}\quad R(h)\cap R(k)\ne\varnothing.
```

Build a graph $G$ on broker inputs. For every conflicting pair, join $x(h)$ and $x(k)$. A receipt function $g$ identifies the caller exactly when it gives conflicting inputs different symbols.

```math
\{x,y\}\in E(G) \Rightarrow g(x)\ne g(y).
```

A loop makes identification impossible. Otherwise, for a finite graph with at least one vertex, the smallest receipt alphabet has size $\chi(G)$. One bit suffices exactly when the graph is bipartite. This is the [zero-error coding](https://ieeexplore.ieee.org/document/1055607/) argument behind [Theorem 2](proofs/Alias.lean#L18).

## Reproduce the results

Run `make verify` from the repository root with [elan](https://github.com/leanprover/elan), Make and Python 3.10+. The repository pins Lean 4.37.1.

The [verifier](verify.py) checks all 82 proofs against their original statements, audits their axioms and runs the [experiments](experiments/checks.py). It writes `verification.txt`. To see just the three receipt examples, run `lean --run proofs/Alias.lean`.

[Citation](CITATION.cff) · [MIT license](LICENSE) © 2026 Scott Moore
