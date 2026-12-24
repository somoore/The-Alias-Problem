"""Compare equal audit records under different dispatch histories. Python 3.11+."""
import asyncio
from contextlib import ExitStack
from importlib.metadata import version
import itertools
import json
from pathlib import Path
import selectors
import subprocess
import sys
from tempfile import TemporaryDirectory

from mcp import ClientSession, StdioServerParameters, types
from mcp.client.stdio import stdio_client

HERE = Path(__file__).resolve().parent
PAIRS = {11: (1, 2), 12: (2, 3), 13: (3, 1)}
# Each trial has a fresh downstream session. Each worker lives across the trials.
TRIALS = [(r, order) for r, pair in PAIRS.items() for order in (pair, pair[::-1])]


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


class Dispatch:
    """Read the actual SDK-assigned ID immediately before sending the request."""
    def __init__(self, stream, roster):
        self.stream = stream
        self.roster = roster
        self.owner = None
        self.receipts = []
        self.frames = []

    async def __aenter__(self):
        await self.stream.__aenter__()
        return self

    async def __aexit__(self, *args):
        return await self.stream.__aexit__(*args)

    async def send(self, outgoing):
        rpc = outgoing.message.root
        if isinstance(rpc, types.JSONRPCRequest) and rpc.method == "tools/call":
            self.frames.append(rpc.model_dump(mode="json", by_alias=True, exclude_none=True))
            self.receipts.append({
                "request_id": rpc.id,
                "slot": PAIRS[self.roster].index(self.owner),
                "instance": self.owner,
            })
        await self.stream.send(outgoing)


def next_call(workers, channels, ground_truth):
    # The test driver selects who acts. The gateway only uses the ready pipe.
    workers[ground_truth].stdin.write("go\n")
    workers[ground_truth].stdin.flush()
    ready = channels.select(timeout=10)
    check(len(ready) == 1, "Expected exactly one worker request")
    key, _ = ready[0]
    return key.data, json.loads(key.fileobj.readline())


async def execute(workers, channels, roster, schedule, log_path):
    server = StdioServerParameters(command=sys.executable, args=[
        "-B", str(HERE / "service.py"), str(log_path)
    ])
    async with stdio_client(server) as (reader, writer):
        dispatch = Dispatch(writer, roster)
        async with ClientSession(reader, dispatch) as session:
            await session.initialize()
            await session.list_tools()
            for expected in schedule:
                dispatch.owner, request = next_call(workers, channels, expected)
                result = await session.call_tool(**request)
                check(not result.isError and result.content[0].text ==
                      (HERE / "note.txt").read_text(encoding="utf-8"), "Unexpected response")
                dispatch.owner = None
    events = [json.loads(line) for line in log_path.read_text().splitlines()]
    return {
        "events": events,
        "requests": dispatch.frames,
        "roster": roster,
        "receipts": dispatch.receipts,
    }


def recover(events, receipts, roster):
    """Strict join inside a single session. Reject missing or reused keys."""
    ids = [event["request_id"] for event in events]
    by_id = {row["request_id"]: row for row in receipts}
    if len(set(ids)) != len(ids) or len(by_id) != len(receipts) or set(by_id) != set(ids):
        return None
    if roster is None:
        return tuple(by_id[i]["instance"] for i in ids)
    return tuple(PAIRS[roster][by_id[i]["slot"]] for i in ids)


def validate(results):
    for trial, (_, truth) in zip(results, TRIALS, strict=True):
        events, rows = trial["events"], trial["receipts"]
        check(len(events) == len(rows) == len(trial["requests"]) == 2, "Call count")
        check([event["request_id"] for event in events] == [2, 3], "Unexpected session IDs")
        for event, frame, receipt in zip(events, trial["requests"], rows, strict=True):
            check(event["request_id"] == frame["id"] == receipt["request_id"], "ID mismatch")
            check(frame["method"] == "tools/call" and frame["params"] == {
                "name": event["tool"], "arguments": {"resource": event["resource"]},
            }, "The server and client disagree about the operation")
            check(event["account"] == "shared-demo" and event["outcome"] == "read",
                  "Unexpected service projection")
        check(events == results[0]["events"], "Server audit projections differed")
        check(trial["requests"] == results[0]["requests"], "MCP requests differed")
        # Deliberately reorder the evidence to avoid relying on insertion order.
        for roster in (trial["roster"], None):
            check(recover(events, rows[::-1], roster) == truth, "Wrong caller")
            check(recover(events, rows[1:], roster) is None, "Missing receipt accepted")
            check(recover(events, rows + rows[:1], roster) is None, "Duplicate accepted")
    check(len({schedule[0] for _, schedule in TRIALS}) == 3, "No three-way ambiguity")
    # Negative control. Discarding the session boundary lets a second complete
    # receipt set silently pass the ID-only join with both answers wrong.
    for roster in (11, None):
        swapped = recover(results[0]["events"], results[1]["receipts"], roster)
        check(swapped == (2, 1) and TRIALS[0][1] == (1, 2), "Expected a false match")


def model(results):
    # Counterfactual report policies for each first call. Report 11 gives (1,2),
    # 12 gives (2,3), 13 gives (3,1). Later snapshots keep the actual caller.
    stable, drift = [], []
    for trial in results:
        roster, row = trial["roster"], trial["receipts"][0]
        x, y = PAIRS[roster]
        stable.append((x, y, row["slot"], roster))
        if row["slot"] == 0:
            for report, pair in PAIRS.items():
                if row["instance"] in pair:
                    drift.append((x, y, row["slot"], report))
    full = set(stable) | set(drift)
    check(len(stable) == len(drift) == 6 and len(full) == 9, "Unexpected model size")
    # Count binary assignments on distinct (roster, slot) inputs, not on rows.
    def identifies(rows, code):
        observations = {}
        for x, y, slot, report in rows:
            caller = (x, y)[slot]
            key = (report, code[x, y, slot])
            if observations.setdefault(key, caller) != caller:
                return False
        return True

    def count_binary(rows):
        inputs = sorted({r[:3] for r in rows})
        return sum(identifies(rows, dict(zip(inputs, bits, strict=True)))
                   for bits in itertools.product((0, 1), repeat=len(inputs)))

    check(count_binary(stable) == 8, "Expected two orientations per pair")
    check(count_binary(drift) == count_binary(full) == 0, "Unexpected binary rule")
    slot_code = {(x, y, s): s for x, y, s, _ in full}
    id_code = {(x, y, s): (x, y)[s] for x, y, s, _ in full}
    check(identifies(stable, slot_code), "Shared roster should work")
    check(identifies(full, id_code), "Three symbols should work")
    # Under both histories, report 11 and slot 0 survive, but caller 2 becomes 1.
    for trial, expected in ((results[0], 1), (results[2], 2)):
        first = trial["events"][:1], trial["receipts"][:1]
        check(recover(*first, 11) == (1,) and recover(*first, None) == (expected,),
              "Drift example did not reproduce")
    return stable, sorted(drift, key=lambda r: (r[-1], r[0])), sorted(full)


async def main():
    check(version("mcp") == "1.29.0", "Install requirements.txt first")
    with ExitStack() as stack:
        tmp = Path(stack.enter_context(TemporaryDirectory(dir=HERE)))
        channels = stack.enter_context(selectors.DefaultSelector())
        workers = {}
        for instance in (1, 2, 3):
            process = stack.enter_context(subprocess.Popen(
                [sys.executable, "-I", "-B", str(HERE / "worker.py")],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
            workers[instance] = process
            channels.register(process.stdout, selectors.EVENT_READ, data=instance)
        results = []
        for i, (roster, schedule) in enumerate(TRIALS):
            async with asyncio.timeout(30):
                results.append(await execute(workers, channels, roster, schedule, tmp / str(i)))
    validate(results)
    stable, drift, full = model(results)

    def table(rows):
        return "".join(" ".join(map(str, row)) + "\n" for row in rows)

    artifacts = {
        "trials.json": json.dumps(results, indent=2, sort_keys=True) + "\n",
        "oracle.json": json.dumps([schedule for _, schedule in TRIALS]) + "\n",
        "stable.txt": table(stable),
        "drift.txt": table(drift),
        "full.txt": table(full),
    }
    for filename, content in artifacts.items():
        if sys.argv[1:] == ["--capture"]:
            (HERE / filename).write_text(content, encoding="utf-8")
        else:
            check(content == (HERE / filename).read_text(encoding="utf-8"),
                  "Fixture drift in " + filename)
    print("PASS: 3 workers, 6 alternative sessions, 12 successful MCP tool calls.")
    print("Identical server audit and tools/call projections in all six sessions.")
    print("Both instance IDs and preserved roster + slot recover all 12 calls.")
    print("Missing and duplicate receipts rejected. Drift can misidentify caller 2 as 1.")
    print("Negative control: a cross-session receipt swap fooled the ID-only join.")
    print("Working binary rules: stable 8/64, drift 0/8, full 0/64.")
    print("Three symbols suffice for all nine rows.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--capture"]):
        sys.exit("Usage: python run.py [--capture]")
    asyncio.run(main())
