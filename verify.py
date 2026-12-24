"""Check all three papers with Lean and Python. Check the SMT example using a local or temporary Z3."""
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
    # Check the current proof against its fully applied type recorded at v0.1.0.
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


def project_audit():
    """Build the pinned dependency graph and audit compiled declarations, including private ones."""
    # Refresh the cache when the toolchain, pinned packages or imports change.
    modules = sorted(Path("proofs").glob("*.lean"))
    fingerprint = hashlib.sha256()
    for file in [Path("lake-manifest.json"), Path("lean-toolchain"), Path("lakefile.toml")]:
        fingerprint.update(file.read_bytes())
    for src in modules:
        fingerprint.update(src.name.encode())
        for line in src.read_bytes().splitlines():
            if line.startswith(b"import "):
                fingerprint.update(line)
    stamp = Path(".lake/proof-cache")
    key = fingerprint.hexdigest()
    if os.getenv("USE_MATHLIB_CACHE") == "0":
        # Lake still builds all prerequisites, including any missing Mathlib modules.
        os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
        yield "Building from pinned sources and local artifacts without fetching the Mathlib cache"
    elif not stamp.exists() or stamp.read_text() != key:
        yield "Preparing pinned Lean dependencies (first build may take several minutes)"
        run("lake", "exe", "cache", "get", *(src.stem for src in modules))
        stamp.write_text(key)
    yield "Building all proofs and checking axiom dependencies"
    run("lake", "build", "AliasProblem")
    result = run("lake", "env", "lean", "-DwarningAsError=true", "verification/Audit.lean")
    counts = dict(re.findall(r"^checked (\w+) (\d+)$", result, re.M))
    sources = {str(path.relative_to("proofs").with_suffix("")) for path in Path("proofs").rglob("*.lean")}
    if set(counts) != sources:
        raise ValueError(f"Incomplete module audit: {sources ^ set(counts)}\n{result}")
    total = sum(map(int, counts.values()))
    yield f"Axiom audit · {len(counts)} modules, {total} theorem and definition declarations"
    yield "Identity · exact fixed-length receipt sizes and hidden grant obstruction"
    yield "Delegation · fixed paths, selected records and a two-hop counterexample"
    yield "Replay · worst-case number of new calls for deterministic strategies"
    yield "Sweep · optimal plan for unit charges, at most n strict swaps and 2n switch times"
    yield "Heap sweep · plan and worst perturbation, queue operations and streaming cost model"
    yield "NP-completeness · single and coupled, unit budget, fixed k = 1, binary fractions, dyadic cases"


def replay_kernel():
    modules = sorted(src.stem for src in Path("proofs").glob("*.lean"))
    # Replay in small processes so previous environments can be released.
    batches = [modules[i:i + 5] for i in range(0, len(modules), 5)]
    result = "\n".join(run("lake", "env", "leanchecker", "-v", *batch) for batch in batches)
    replayed = sorted(re.findall(r"^replaying (\w+)\s*$", result, re.M))
    if replayed != modules:
        raise ValueError(f"Incomplete kernel replay\n{result}")
    return f"Kernel replay · all {len(modules)} project modules"


def check_smt():
    # No system install. Pin the platform wheels by their SHA-256 digests.
    with tempfile.TemporaryDirectory() as tmp:
        z3 = shutil.which("z3")
        if not z3:
            run(sys.executable, "-m", "pip", "install", "--disable-pip-version-check",
                "--no-deps", "--only-binary=:all:", "--require-hashes",
                "--target", tmp, "-r", "verification/z3.txt")
            z3 = shutil.which("z3", path=str(Path(tmp) / "bin"))
            if not z3:
                raise ValueError("Z3 executable missing. Install z3 on PATH and retry.")
        version = run(z3, "-version").splitlines()[0]
        answers = run(z3, "experiments/identity.smt2")
        if answers.split() != ["sat", "unsat", "sat", "unsat"]:
            raise ValueError(f"Unexpected SMT results\n{answers}")
        return f"SMT · {version} · 4 expected answers"


def external_check():
    """Check the exported proof terms and their dependencies with a second type checker."""
    bindir = Path(run("lean", "--print-prefix")) / "bin"
    exporter = shutil.which("leanexport", path=str(bindir))
    checker = shutil.which("nanoda_bin", path=str(bindir))
    if not exporter or not checker:
        if os.getenv("GITHUB_ACTIONS") == "true":
            raise ValueError("The CI toolchain must include leanexport and Nanoda")
        return "External check skipped · this Lean distribution lacks leanexport or Nanoda"
    modules = ["Optimum", "DyadicComplete", "SweepResult", "Receipt", "ReplayAdaptive", "HopGrants"]
    targets = [
        "Selection.single_npComplete", "Selection.coupled_npComplete",
        "Selection.fixed_one_npComplete", "Selection.Fractions.np_complete",
        "Selection.Fractions.threshold_npComplete", "Near.np_complete",
        "Sweep.Events.selection", "Sweep.Events.scan_optimal", "Sweep.Events.endpoint_iff",
        "Sweep.Events.heap_selection", "Sweep.Events.heap_bounds",
        "Sweep.Heap.sort_spec", "Sweep.Heap.push_bound", "Sweep.Heap.pop_bound",
        "Alias.receipt_bits", "Alias.synthesis", "Alias.hidden_grant",
        "Alias.HopGrants.hidden_hop", "Alias.HopGrants.compose",
        "Alias.HopGrants.selected_iff", "Alias.HopGrants.TwoHops.actors_alone_fail",
        "Alias.HopGrants.TwoHops.keep_second_iff", "Alias.HopGrants.TwoHops.second_bit_suffices",
        "Replay.Study.minimax", "Replay.Study.additive_minimax",
    ]
    with tempfile.TemporaryDirectory() as tmp:
        export = Path(tmp) / "proofs.ndjson"
        config = Path(tmp) / "nanoda.json"
        with export.open("wb") as out:
            proc = subprocess.run(["lake", "env", exporter, *modules, "--", *targets],
                                  stdout=out, stderr=subprocess.PIPE)
        if proc.returncode:
            raise ValueError(f"Proof export failed: {proc.stderr.decode(errors='replace')}")
        config.write_text(json.dumps({
            "export_file_path": str(export), "num_threads": 2,
            "permitted_axioms": sorted(ALLOWED), "unpermitted_axiom_hard_error": True,
            "nat_extension": True, "string_extension": True, "print_success_message": True,
            "pp_to_stdout": True, "pp_declars": targets, "pp_options": {"proofs": False},
        }))
        report = run(checker, str(config))
        # An export of an empty environment would otherwise pass a type checker.
        result = re.search(r"Checked (\d+) declarations with no errors", report)
        if not result or any("theorem " + name + " " not in report for name in targets):
            raise ValueError(f"Incomplete external verification\\n{report}")
        return f"Nanoda · {len(targets)} results, {result[1]} declarations including dependencies"


def verify():
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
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
    yield from project_audit()
    yield replay_kernel()
    yield external_check()
    yield "Axiom allowlist · " + ", ".join(sorted(ALLOWED))
    demo = run("lean", "--run", "proofs/Alias.lean")
    for title, verdict in [("Shared roster", "Slot bit works"),
                           ("Opposite order", "Slot bit fails"),
                           ("Uncertain roster", "No one-bit function of roster and slot works.")]:
        block = demo.split(title + "\n", 1)
        if len(block) != 2 or verdict not in re.split(r"\n\S", block[1])[0]:
            raise ValueError(demo)
    yield "Receipt examples · 3 expected verdicts"
    yield check_smt()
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
