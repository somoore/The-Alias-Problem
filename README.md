![The Alias Problem](assets/banner.webp)

If two agents use my credentials, what would I have to log to prove which one called a tool?

[Paper](paper/paper.md) · [PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/paper.pdf) · [Research contributions and proof index](RESEARCH.md)

## Two candidates, one bit?

A broker sees an ordered pair and records which agent called. If the reviewer sees the same pair in the same order, one bit identifies the caller. Suppose instead the report can change to any pair containing the caller. Every report still leaves two candidates.

With $n \ge 2$ agents and all ordered pairs possible, [Theorem 1](proofs/Alias.lean#L103) gives the minimum fixed-length receipt size.

```math
b_{\mathrm{fixed}}=1,\qquad b_{\mathrm{drift}}=\lceil\log_2 n\rceil.
```

Pick one dispatch per caller. Under unrestricted drift, dispatches by $i$ and $j$ can both produce the report $(i,j)$. Their receipts must differ. This holds for every pair, so the broker needs $n$ symbols. Sending the caller’s index suffices.

I assume the broker knows who called and can bind the receipt to the request. Even then, [two grants may fit](paper/paper.md#05--whose-authority-did-ash-use).

More generally, join two broker inputs if they can produce the same report with different callers. A loop makes identification impossible. Otherwise the minimum alphabet size is the chromatic number $\chi(G)$ by [Theorem 2](proofs/Alias.lean#L18).

## Choosing evidence and replaying an investigation

**Selection (§§6–8).** [Lhomme et al., §5](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf#page=9) left two reciprocal-weight cases open. I propose a common NP-completeness proof for W-Con-Car $(p)$ and W-Con-Car $(p,k)$ when any positive increase costs $1/d_i$ against a unit budget.

**Unit charges (§§9–10).** When each increase costs one unit, the single-selection problem admits a sweep with at most $p+n$ exchanges. For growing $p$ with $p^2/\log n \to \infty$, this improves the operation bound in [Theorem 1 of that paper](https://pagesperso.ls2n.fr/~gurevsky-e/articles/TCS2026.pdf#page=5).

```math
O(\min\{np^2+n\log n,n^2\}) \quad\longrightarrow\quad O(n\log n).
```

**Replay (§§11–12).** Given earlier replies, which calls can I skip? For a deterministic investigator, Theorem 5 counts exactly how many new masks must be queried in the worst case to find a cheapest disagreement or certify none within budget.

## Verification

Run `make verify` with [elan](https://github.com/leanprover/elan), Make and Python 3.10+. Lean 4.37.1 checks 82 declarations against their original types. The verifier writes axiom and experiment results to `verification.txt`. See [what remains on paper](RESEARCH.md#theorem-to-proof-index).

[Citation](CITATION.cff) · [MIT license](LICENSE) © 2026 Scott Moore
