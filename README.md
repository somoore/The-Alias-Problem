<p align="center">
  <img src="assets/banner.webp" width="640" alt="The Alias Problem">
</p>

## Which agent read the file?

The audit log says I did. Two agents were using my account.

They shared a model, a role and a credential. Either could have left that entry. Which running instance do I stop? Which grant do I revoke?

A language model can rank guesses. An SMT solver can show that both callers fit. I want to know **what evidence would tell them apart**.

### Minimum receipt size

I call the gateway that routes tool calls the *broker*. I trust it to know which instance called. The *receipt* is a few extra bits it binds to the request at dispatch.

Any two of $`n\ge 2`$ agents can be on the roster, in either order. Either can call. The broker writes the receipt before it knows which log I’ll see.

```math
b_{\mathrm{shared}}=1,\quad b_{\mathrm{drift}}=\lceil\log_2 n\rceil
```

**Shared.** I see the same ordered pair as the gateway. One bit tells me the caller’s slot, first or second.

**Drift.** The roster is rebuilt later. My log can show any pair containing the caller. Pick any two callers. The same report could follow either call, so their receipts must differ. For 1,024 agents I need ten bits.

My log shows **Ash, Bea**. The receipt says **first**. That means Ash if the gateway saw (Ash, Bea) and Bea if it saw (Bea, Cy).

**I see the same two names either way.** How much I need to record depends on what the gateway and I still know in common.

### [What to record](paper/paper.md#what-to-record)

- **At dispatch**, bind the caller to the request ID. Save the ordered pair with the slot bit, or use a stable instance ID.

- **For delegated access**, record the grant where it’s chosen. Ash can read the file under a support grant or a scheduled job’s grant. If both look identical to the gateway and leave the same log, no receipt it writes can distinguish them.

The [worst-case bound](paper/paper.md#what-is-measured) covers one fixed-length receipt per request. It excludes the roster, authentication, integrity and delivery.

### Check a logging scheme

Run `lean --run proofs/Alias.lean` from the repository root. This needs Lean 4.37.1 alone.

In the last example, report 11 names Ash and Bea (agents 1 and 2). The checker tests the slot bit, then asks whether any one-bit rule works.

> Slot bit fails. Agents 1 and 2 can both yield [11] with symbol 0.<br>
> No one-bit function of roster and slot works.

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

## Working papers

[Agent identity](paper/paper.md) covers what to log. [Investigation replay](paper/replay.md) covers which checks to rerun when evidence is missing.

[Robust selection](paper/selection.md) looks at two separate questions Lhomme et al. left open about choosing items before their costs change.

## Verification

Run [`make verify`](RESEARCH.md#reproduction) to check the Lean proofs and reproduce the experiments.

[Proof index](RESEARCH.md#theorem-to-proof-index) · [Citation](CITATION.cff) · [MIT license](LICENSE)

---

Scott Moore · Security researcher<br>
Working papers awaiting peer review
