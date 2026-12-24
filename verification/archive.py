"""Build a local research archive from a clean, verified Git revision."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED


# Only public paper and verification inputs belong in this archive.
FILES = (
    "README.md", "RESEARCH.md", "CITATION.cff", "LICENSE", "Makefile",
    ".zenodo.json", "assets/banner.webp", "lean-toolchain", "lakefile.toml",
    "lake-manifest.json", "verify.py", "verification/Audit.lean",
    "verification/archive.py", "verification/z3.txt", "proofs/v0.1.0-types.json",
    "experiments/checks.py", "experiments/crosscheck.py", "experiments/refute.py",
    "experiments/identity.smt2", "paper/priority.md", "paper.md", "paper.pdf",
    "experiments/mcp/README.md",
    "experiments/mcp/check.py",
    "experiments/mcp/drift.txt",
    "experiments/mcp/full.txt",
    "experiments/mcp/note.txt",
    "experiments/mcp/oracle.json",
    "experiments/mcp/requirements.txt",
    "experiments/mcp/run.py",
    "experiments/mcp/service.py",
    "experiments/mcp/stable.txt",
    "experiments/mcp/trials.json",
    "experiments/mcp/worker.py",
    *(f"paper/{paper}.{ext}" for paper in ("paper", "replay", "selection")
      for ext in ("md", "tex", "pdf")),
)


def git(*args):
    return subprocess.check_output(["git", *args])


def sources():
    if git("status", "--porcelain", "--untracked-files=no"):
        sys.exit("Commit or set aside tracked changes before archiving.")
    revision = git("rev-parse", "HEAD").decode().strip()
    proofs = git("ls-files", "--", "proofs/*.lean").decode().splitlines()
    if sorted(proofs) != sorted(str(p) for p in Path("proofs").rglob("*.lean")):
        sys.exit("The proof tree differs from the tracked source files.")
    files = {}
    for name in (*FILES, *proofs):
        path = Path(name)
        data = git("show", f"{revision}:{name}")
        if path.is_symlink() or path.read_bytes() != data:
            sys.exit(f"Source differs from the recorded revision: {name}")
        files[name] = data
    return revision, files


def write_archive(revision, files, report):
    if not report.splitlines() or report.splitlines()[-1] != b"PASS":
        sys.exit("A passing verification report is required.")
    contents = {**files, "COMMIT.txt": (revision + "\n").encode(),
                "evidence/verification.txt": report}
    contents["SHA256SUMS"] = "".join(
        f"{hashlib.sha256(data).hexdigest()}  {name}\n"
        for name, data in sorted(contents.items())
    ).encode()
    label = "alias-review-" + revision[:12]
    target = Path(label + ".zip")
    with tempfile.TemporaryDirectory(dir=".") as tmp:
        temp = Path(tmp) / target
        with ZipFile(temp, "w") as archive:
            for name, data in sorted(contents.items()):
                entry = ZipInfo(f"{label}/{name}")
                entry.external_attr = 0o100644 << 16
                archive.writestr(entry, data, compress_type=ZIP_DEFLATED)
        with ZipFile(temp) as archive:
            for name, data in contents.items():
                if archive.read(f"{label}/{name}") != data:
                    sys.exit(f"Archive mismatch: {name}")
        temp.replace(target)
    return target


if __name__ == "__main__":
    head, files = sources()
    subprocess.run([sys.executable, "verify.py"], check=True)
    if (head, files) != sources():
        sys.exit("The checkout changed during verification.")
    print(write_archive(head, files, Path("verification.txt").read_bytes()))

