![The Alias Problem](assets/banner.webp)

The log says I read a file. Two agents use my account. Which running instance sent the request? That’s what I mean by **agent identity**.

A trusted broker knows the caller. Any ordered pair of $n\ge 2$ agents can be on duty, and either one can call. How many extra bits must the broker bind to the request?

```math
b_{\mathrm{shared}}=1,\qquad b_{\mathrm{drift}}=\lceil\log_2 n\rceil
```

If both sides keep the ordered pair, log the slot. If the reviewer can see any pair containing the caller, log the caller’s index in the full list.

An SLM or LLM can rank guesses. An SMT solver can expose ambiguity. I want to know what evidence would settle it.

[Agent identity](paper/paper.md) · [Robust selection](paper/selection.md) · [Investigation replay](paper/replay.md)

[Proof index](RESEARCH.md) · [`make verify`](RESEARCH.md#reproduction) · [Cite](CITATION.cff) · [MIT](LICENSE)

Scott Moore · Security researcher · Working papers awaiting peer review
