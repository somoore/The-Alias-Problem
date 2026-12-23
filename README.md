<p align="center">
  <img src="assets/banner.webp" width="640" alt="The Alias Problem">
</p>

## Which agent read the file?

The audit log says I did. Two agents were using my account.

An SLM or LLM can rank guesses. An SMT solver can show that both agents fit the log. I want to know **what evidence would tell them apart**.

### Minimum receipt size

Any ordered pair of $`n\ge 2`$ agents can be on duty, and either agent can call. A trusted broker knows the caller and binds a fixed-length receipt to the request.

```math
b_{\mathrm{shared}}=1,\quad b_{\mathrm{drift}}=\lceil\log_2 n\rceil
```

If I see the same ordered pair as the broker, **one bit** identifies the caller’s slot.

If my log can show any pair containing the caller, I need **ten bits** for 1,024 agents.

## Working papers

[Agent identity](paper/paper.md) asks what to record when a request goes out. [Investigation replay](paper/replay.md) asks which checks I need to rerun when evidence goes missing.

[Robust selection](paper/selection.md) is a separate problem. I study two questions Lhomme et al. left open about choosing items before their costs change.

## Verification

Run [`make verify`](RESEARCH.md#reproduction) to check the Lean proofs and reproduce the experiments.

[Proof index](RESEARCH.md#theorem-to-proof-index) · [Citation](CITATION.cff) · [MIT license](LICENSE)

---

Scott Moore · Security researcher<br>
Working papers awaiting peer review
