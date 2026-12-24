# Identifying a caller through a shared MCP session

This local experiment uses the Python Model Context Protocol SDK and a read-only test service. Three synthetic workers issue identical requests for `note.txt`. They run under the same OS account. The server records a fixed application label, `shared-demo`. This experiment uses no cloud credentials, OAuth tokens, language models or external services.

## Run

Use Python 3.11 or newer on a POSIX system with selectable subprocess pipes. I tested Python 3.12.16 and MCP 1.29.0 on Linux. From the repository root, with Lean 4.37.1 installed, run

```sh
python3 -m venv .venv
. .venv/bin/activate
cd experiments/mcp
pip install -r \
  requirements.txt
cd ../..
make case-study
```

Installation may require a network connection. The test runs locally, launches new processes and compares the results against the supplied files. Only use `run.py` with `--capture` to replace the saved files deliberately.

## What was measured

The launcher starts three workers on separate pipes. Each instance number refers to one worker process for its lifetime. The test driver triggers workers in the order recorded separately in `oracle.json`. The gateway determines the caller from the ready pipe. Only the link from the gateway to the service uses MCP. The workers send only the tool name and arguments.

Each of six alternative executions opens a fresh MCP stdio session. The gateway sends two serial calls through the same client to the same service process within that execution. The server reads the file and records the application label, tool, resource, outcome and actual JSON-RPC request ID. The gateway observes the SDK-assigned ID at send time. The first two protocol requests initialize the session and list tools, so the reads have IDs 2 and 3.

In `trials.json`, compare the first two entries. The `events` arrays match. So do the outbound `tools/call` request objects in `requests`. Worker 1 sent the first call in one execution and worker 2 sent it in the other. Array position across trials, timing and process metadata are outside the retained evidence.

Two receipt schemes recover all 12 callers. One uses the `instance` field alone. The other uses `slot` with the ordered roster captured at dispatch. Both schemes join on request ID **within the same session**. The test groups receipts by session and trusts that grouping. Each ignores the other scheme's payload. The verifier reverses the receipt order before joining.

The join rejects missing and duplicate receipts. A negative control swaps the entire second receipt set into the first session. Once the session boundary is discarded, the ID-only join accepts both rows and reverses both answers. A deployment would need a protected binding to the session and request, freshness checks and a trustworthy record of roster membership.

## What was modeled

Each model uses only the first read of each relevant execution. A row contains the two roster members at dispatch, the caller's slot (0 or 1) and a possible report code. Codes 11, 12 and 13 denote (1, 2), (2, 3) and (3, 1). The last column represents the roster available to an investigator. Replacing the recorded roster with a later roster is a hypothetical retention policy. MCP does not supply this roster.

| Table | Rows | Bit rules |
| --- | ---: | ---: |
| `stable` | 6 | 8 of 64 |
| `drift` | 6 | 0 of 8 |
| `full` | 9 | 0 of 64 |

[Stable](stable.txt) keeps the original roster for both slots. [Drift](drift.txt) gives each slot-zero input both possible reports containing the caller. [Full](full.txt) takes the union. Only slot zero can drift in this nine-row table. The last column counts the successful one-bit rules among all possible rules.

For example, worker 2 in slot 0 of (2, 3) can leave report 11. Reading slot 0 against (1, 2) points to worker 1. In the three slot-zero cases, every pair of distinct inputs has a report in common. The gateway must choose its symbol before it knows the report. Three symbols suffice and two cannot work. The counts enumerate all functions from the distinct dispatch inputs in each table to one bit. They exclude the cost of protecting and identifying the request.

Run `make case-tables` from the repository root to check the three saved tables with Python and Lean 4.37.1 alone. This skips the SDK experiment.

The Lean checker finds a bit for the first table and rejects one bit for the other two. The proofs apply to typed rows. They do not certify Python, the SDK, the transport or the completeness of this model.

## Limits

The launcher, channel ownership, gateway and service are trusted. A worker sharing its pipe, a compromised gateway, a replayed receipt or an incomplete record can invalidate attribution. Forks and checkpoint restores would need fresh identities and channel bindings. This case covers serial requests, with no retries or fan-out. It establishes neither who delegated access nor what a person intended. The data show one controlled ambiguity, with no estimate of how frequently it occurs in deployment.
