![The Alias Problem](assets/banner.webp)

The audit log says I read a customer file. Two AI agents use my account. Which one made the call? Which grant did it use?

Here, **agent identity** means the specific running instance behind a request.

## Why math?

An SLM or LLM can rank explanations. When two callers leave identical logs, the logs alone can’t settle it. An [SMT solver](experiments/identity.smt2) can find that ambiguity in a model.

I want to know **what to log at dispatch**.

Suppose a trusted broker knows the caller and binds a receipt to the request. Any ordered pair among $n \ge 2$ agents is possible. Every report names two candidates. How many extra bits guarantee identification?

```math
b_{\mathrm{shared}}=1,\qquad b_{\mathrm{drift}}=\lceil\log_2 n\rceil
```

If the ordered pair survives, record the slot. If any pair containing the caller can survive, record the caller ID. To distinguish grants, log the choice at authorization.

[Agent identity](paper/paper.md) · [Robust selection](paper/selection.md) · [Investigation replay](paper/replay.md)

[Proof index](RESEARCH.md) · [Run `make verify`](RESEARCH.md#reproduction) · [Citations](RESEARCH.md#citation) · [MIT](LICENSE)
