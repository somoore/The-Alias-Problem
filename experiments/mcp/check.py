"""Run the SDK experiment, then check each inferred table with the Lean solver."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if len(sys.argv) == 1:
    subprocess.run([sys.executable, "-B", str(HERE / "run.py")], cwd=ROOT, check=True)
elif sys.argv[1:] != ["--tables-only"]:
    sys.exit("Usage: check.py [--tables-only]")
for model in ["stable", "drift", "full"]:
    result = subprocess.run(
        ["lean", "--run", "proofs/Alias.lean", f"experiments/mcp/{model}.txt"],
        cwd=ROOT, text=True, capture_output=True,
    )
    print(model + ".txt", result.stdout, sep="\n", end="")
    if result.stderr:
        print(result.stderr, file=sys.stderr)
    result.check_returncode()
    lines = {line.strip() for line in result.stdout.splitlines()}
    accepts = {"Slot bit works", "Computed bit works"} <= lines
    rejects = "No one-bit function of roster and slot works." in lines
    if (accepts, rejects) != (model == "stable", model != "stable"):
        sys.exit(f"Unexpected Lean verdict for {model}.")
print("PASS")
