# The Alias Problem

If two agents use my credentials to call the same tool, what would I need to log to prove which one made the call? And if I can answer that, do I know which grant it used?

I started working on this because of my background in automated reasoning and formal verification at AWS. The part that caught my attention was how much depends on what the broker knew **when it issued the receipt**. You can keep the same two names in every report and still go from needing one bit to needing a full agent ID.

[Read the paper](paper/paper.md) · [Download the PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper/paper.pdf) · [Research notes and proof index](RESEARCH.md)

## Run it locally

With [elan](https://github.com/leanprover/elan), Make and Python 3.10+ installed, run the following from the repository root.

```sh
make verify
```

This uses Lean 4.37.1 and writes the results to `verification.txt`. For just the three examples, run `lean --run proofs/Alias.lean`.

The PDF describes the [original 4.19.0 release](https://github.com/somoore/The-Alias-Problem/tree/v0.1.0). The [mobile copy](paper/paper.md) has the current commands.

[Citation](CITATION.cff) · [MIT license](LICENSE) © 2026 Scott Moore
