"""Replay the proof target and record exact revision, source hashes, and exits."""
import argparse
import datetime
import hashlib
import json
import pathlib
import re
import shutil
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[3]
parser = argparse.ArgumentParser()
parser.add_argument("output", type=pathlib.Path)
parser.add_argument("--fresh", action="store_true", help="remove only Codegree build artifacts")
args = parser.parse_args()
output = args.output.resolve()
if output == ROOT or ROOT in output.parents:
    raise RuntimeError("Evidence output must be outside the repository")
output.mkdir(parents=True, exist_ok=True)

def capture(command):
    return subprocess.check_output(command, cwd=ROOT, text=True).strip()

head = capture(["git", "rev-parse", "HEAD"])
if capture(["git", "status", "--porcelain"]):
    raise RuntimeError("Commit or stash changes before exact-revision verification")
inputs = sorted(
    [ROOT / "lean-toolchain", ROOT / "lake-manifest.json", ROOT / "lakefile.toml",
     ROOT / ".github/workflows/codegree-644.yml",
     ROOT / "research/free-variants/644_codegree_certificate.py"]
    + list(pathlib.Path(__file__).parent.rglob("*.lean"))
    + list(pathlib.Path(__file__).parent.glob("*.py"))
)
hashes = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}
fingerprint = hashlib.sha256(
    "".join(f"{p}\0{digest}\n" for p, digest in sorted(hashes.items())).encode()
).hexdigest()
for path in inputs:
    if path.suffix == ".lean" and re.search(
        r"\b(?:sorry|admit|native_decide|implemented_by)\b|^\s*axiom\s",
        path.read_text(), re.MULTILINE
    ):
        raise RuntimeError(f"Unapproved proof escape in {path.relative_to(ROOT)}")

if args.fresh:
    for base in [ROOT / ".lake/build/lib/lean", ROOT / ".lake/build/ir"]:
        generated = base / "Codegree"
        if generated.exists():
            shutil.rmtree(generated)
        for generated in base.glob("Codegree.*"):
            if generated.is_file():
                generated.unlink()

records = []
def run(label, command, expect_success=True):
    logfile = output / f"{label}.txt"
    with logfile.open("w") as stream:
        proc = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    records.append({"label": label, "exit_code": proc.returncode,
                    "log": logfile.name,
                    "sha256": hashlib.sha256(logfile.read_bytes()).hexdigest()})
    print(f"{label}: exit {proc.returncode}", flush=True)
    if (proc.returncode == 0) != expect_success:
        raise RuntimeError(logfile.read_text()[-16000:])

lake = shutil.which("lake")
if lake is None:
    raise RuntimeError("lake is not on PATH")
run("build", [lake, "--wfail", "build", "Codegree"])
run("axioms", [lake, "env", "lean", "-DwarningAsError=true",
              "research/free-variants/codegree/Codegree/Audit.lean"])
audit = ["python3", "research/free-variants/codegree/audit.py"]
run("axiom-gate", audit + [str(output / "axioms.txt")])
run("certificate", ["python3", "research/free-variants/644_codegree_certificate.py"])
run("certificate-optimized",
    ["python3", "-O", "research/free-variants/644_codegree_certificate.py"])

actual = (output / "axioms.txt").read_text()
first = actual.splitlines(keepends=True)[0]
mutants = {
    "audit-reject-missing": actual[len(first):],
    "audit-reject-duplicate": actual + first,
    "audit-reject-sorryAx": actual.replace("propext", "sorryAx", 1),
}
for label, mutated in mutants.items():
    fixture = output / f"{label}.input.txt"
    fixture.write_text(mutated)
    run(label, audit + [str(fixture)], expect_success=False)

if capture(["git", "rev-parse", "HEAD"]) != head or capture(["git", "status", "--porcelain"]):
    raise RuntimeError("Revision or worktree changed during verification")
for path, digest in hashes.items():
    if hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != digest:
        raise RuntimeError(f"Proof input changed during verification: {path}")
report = {
    "status": "PASS", "commit": head,
    "proof_input_sha256": fingerprint, "inputs": hashes,
    "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "lean": capture([str(pathlib.Path(lake).with_name("lean")), "--version"]),
    "mathlib_commit": capture(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"]),
    "fresh_codegree_artifacts": args.fresh,
    "commands": records,
    "note": "Local kernel verification; hosted CI status is a separate observation.",
}
(output / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({key: report[key] for key in ["status", "commit", "proof_input_sha256"]}))
