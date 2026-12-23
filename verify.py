"""Check all three papers with Lean and Python. Also run the SMT example if Z3 is installed."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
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


def audit(path, baseline):
    # The four files use simple namespace blocks and one declaration per header.
    # Ask Lean inside each namespace so that private helpers are visible too.
    source = path.read_text(encoding="utf8")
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
    # Recheck each proof against its fully applied type from Lean 4.19.0.
    # This catches a change to a statement even when the new proof compiles.
    for name in sorted(names):
        if name not in baseline:
            raise ValueError(f"Missing reference type for {name}")
        lines.append(f"example : {baseline.pop(name)} := @{name}")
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


def selection_audit():
    """Build the pinned dependency graph and audit compiled declarations, including private ones."""
    # Only fetch the Mathlib closure used by the three entry points. Lake rebuilds
    # local sources on change, even when this download is skipped on a warm build.
    stamp = Path(".lake/selection-cache")
    key = hashlib.sha256(Path("lake-manifest.json").read_bytes() +
                         Path("lean-toolchain").read_bytes()).hexdigest()
    if not stamp.exists() or stamp.read_text() != key:
        yield "Preparing pinned Lean dependencies (first build may take several minutes)"
        run("lake", "exe", "cache", "get", "Completeness", "Fractions", "DyadicComplete")
        stamp.write_text(key)
    yield "Building selection proofs and checking axiom dependencies"
    run("lake", "build", "Selection")
    result = run("lake", "env", "lean", "-DwarningAsError=true", "verification/Audit.lean")
    counts = dict(re.findall(r"^checked (\w+) (\d+)$", result, re.M))
    sources = {str(path.relative_to("proofs").with_suffix("")) for path in Path("proofs").rglob("*.lean")}
    if set(counts) != sources:
        raise ValueError(f"Incomplete module audit: {sources ^ set(counts)}\n{result}")
    total = sum(map(int, counts.values()))
    yield f"Axiom audit · {len(counts)} modules, {total} theorem and definition declarations"
    yield "NP-completeness · single and coupled, unit budget, fixed k = 1, binary fractions, dyadic cases"


def verify():
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    version = run("lean", "--version")
    pin = Path("lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {pin}," not in version:
        raise ValueError(f"Expected Lean {pin}, found {version}")
    yield version
    yield f"Python {sys.version.split()[0]}"
    baseline = json.loads(Path("proofs/v0.1.0-types.json").read_text(encoding="utf8"))
    if len(baseline) != 82:
        raise ValueError("Expected all 82 reference types from v0.1.0")
    for path in sorted(Path("proofs").rglob("*.lean")):
        if re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide)\b", path.read_text(encoding="utf8")):
            raise ValueError(f"{path} contains a disallowed proof token")
    for name in ("Alias", "Anchor", "Replay", "Sweep"):
        yield audit(Path("proofs") / f"{name}.lean", baseline)
    if baseline:
        raise ValueError(f"Missing proofs for {sorted(baseline)}")
    yield "All 82 proofs also type-check against v0.1.0 statements"
    yield from selection_audit()
    yield "Axiom allowlist · " + ", ".join(sorted(ALLOWED))
    demo = run("lean", "--run", "proofs/Alias.lean")
    for title, verdict in [("Shared roster", "Slot bit works"),
                           ("Opposite order", "Slot bit fails"),
                           ("Uncertain roster", "No one-bit function of roster and slot works.")]:
        block = demo.split(title + "\n", 1)
        if len(block) != 2 or verdict not in re.split(r"\n\S", block[1])[0]:
            raise ValueError(demo)
    yield "Receipt examples · 3 expected verdicts"
    if z3 := shutil.which("z3"):
        answers = run(z3, "experiments/identity.smt2")
        if answers.split() != ["sat", "unsat", "sat", "unsat"]:
            raise ValueError(f"Unexpected SMT results\n{answers}")
        yield "Optional SMT example · 4 expected answers"
    else:
        yield "Optional SMT example skipped · z3 not on PATH"
    checks = run(sys.executable, "experiments/checks.py")
    if len(checks.splitlines()) != 5:
        raise ValueError(f"Incomplete experiment output\n{checks}")
    yield checks
    yield run(sys.executable, "experiments/crosscheck.py")
    yield run(sys.executable, "experiments/refute.py")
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
