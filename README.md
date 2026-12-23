![The Alias Problem](banner.webp)

**Two AI agents share a credential. Which one called the tool, and whose authority did it use?**

My work in automated reasoning and formal verification at AWS left me with a question about agent logs. What could I prove to someone who wasn’t there?

Imagine two reports that both name Ash and Birch. If the broker and reviewer agree on their order, one trusted bit identifies the caller. If the roster can change freely after dispatch, the broker may have to write down a full agent ID. Even then, the grant can remain ambiguous.

[Read the paper on mobile](paper.md) · [Download the PDF](https://raw.githubusercontent.com/somoore/The-Alias-Problem/main/paper.pdf) · [Research contributions and proof index](RESEARCH.md)

With [elan](https://github.com/leanprover/elan), Make and Python 3.10+ installed, run this from the repository root.

```sh
make verify
```

The first run downloads Lean 4.19.0 through elan. The report in `verification.txt` covers the proofs, their axioms, three receipt examples and the finite experiments.

I’d love to see a [counterexample](https://github.com/somoore/The-Alias-Problem/issues) or an earlier result I missed.

[Citation](CITATION.cff) · [MIT license](LICENSE) © 2026 Scott Moore
