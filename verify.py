"""Reproduce section 13 using the pinned Lean and Python standard libraries."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = Path("verification.txt")


def run(*args):
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise ValueError(f"{args[0]} exited {result.returncode}\n{result.stdout}")
    return result.stdout.strip()


def audit(path):
    # The four files use simple namespace blocks and one declaration per header.
    # Ask Lean inside each namespace so that private helpers are visible too.
    source = path.read_text(encoding="utf8")
    if re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide)\b", source):
        raise ValueError(f"{path} contains a disallowed proof token")
    stack, names, lines = [], set(), []
    for line in source.splitlines():
        if match := re.fullmatch(r"namespace (\w+)", line):
            stack.append((match[1], []))
        if match := re.match(r"(?:private )?theorem ([\w.]+)", line):
            name = ".".join([s[0] for s in stack] + [match[1]])
            names.add(name)
            stack[-1][1].append(name)
        if stack and line == "end " + stack[-1][0]:
            lines.extend("#print axioms " + n for n in stack.pop()[1])
        lines.append(line)
    if stack or not names or len(names) != len(re.findall(r"\btheorem\s+", source)):
        raise ValueError(f"Review declaration coverage in {path}")
    with tempfile.TemporaryDirectory(dir=".") as tmp:
        copy = Path(tmp) / path.name
        copy.write_text("\n".join(lines) + "\n", encoding="utf8")
        output = run("lean", "-DwarningAsError=true", str(copy))
    seen = set()
    for name, deps in re.findall(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", output):
        extra = {x.strip() for x in deps.split(",") if x.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name} uses {sorted(extra)}")
        seen.add(re.sub(r"^_private[.].*?[.][0-9]+[.]", "", name))
    if seen != names:
        raise ValueError(f"{path} audit mismatch {seen ^ names}\n{output}")
    return f"{path} · {len(names)} theorems checked"


def verify():
    version = run("lean", "--version")
    pin = Path("lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {pin}," not in version:
        raise ValueError(f"Expected Lean {pin}, found {version}")
    yield version
    yield f"Python {sys.version.split()[0]}"
    for module in ("Alias", "Anchor", "Sweep", "Replay"):
        yield audit(Path(module + ".lean"))
    yield "Axiom allowlist · " + ", ".join(sorted(ALLOWED))
    demo = run("lean", "--run", "Alias.lean")
    for title, verdict in [("Shared roster", "Slot bit works"),
                           ("Opposite order", "Slot bit fails"),
                           ("Uncertain roster", "No one-bit function of roster and slot works.")]:
        block = demo.split(title + "\n", 1)
        if len(block) != 2 or verdict not in re.split(r"\n\S", block[1])[0]:
            raise ValueError(demo)
    yield "Receipt examples · 3 expected verdicts"
    checks = run(sys.executable, "checks.py")
    if len(checks.splitlines()) != 5:
        raise ValueError(f"Incomplete experiment output\n{checks}")
    yield checks
    yield "PASS"


if __name__ == "__main__":
    with REPORT.open("w", encoding="utf8") as report:
        try:
            for item in verify():
                print(item, flush=True)
                print(item, file=report, flush=True)
        except (OSError, ValueError) as exc:
            print(f"FAIL · {exc}", file=report)
            sys.exit(f"FAIL · {exc}")
