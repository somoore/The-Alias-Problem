![The Alias Problem](banner.webp)

**Two AI agents share a credential. Which one called the tool, and whose authority did it use?**

My background in automated reasoning and formal verification at AWS got me thinking about what we can actually prove from an agent's records.

Two systems can agree on the two possible callers in every report. If the broker and reviewer share the same ordered pair, one trusted bit settles who called. If that pair can change after dispatch, the broker may need enough bits to name any agent in the system.

The [research preview](paper.md) shows why identifying the caller can still leave the grant in doubt. It also asks which evidence to keep and how many replays it takes to find a change in attribution.

[Download PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper.pdf) · [Cite this work](CITATION.cff) · [Run the checks](checks.py)

Lean proofs for [identity](Alias.lean), [hardness reduction](Anchor.lean), [selection](Sweep.lean) and [replay](Replay.lean)

Try the three examples with Lean 4.19.0.

```sh
lean --run Alias.lean
```

I’d love to hear where the assumptions break in your setup.
