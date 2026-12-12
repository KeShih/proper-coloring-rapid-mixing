"""Check recorded hashes and verdicts. For live kernel checks use the replay scripts."""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess
import sys

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
choice = parser.add_mutually_exclusive_group()
choice.add_argument("--compact", action="store_true", help="skip three large exports")
choice.add_argument("--inputs", type=Path, help="check a separate input directory")
args = parser.parse_args()


def check(condition, message):
    if not condition:
        sys.exit(message)


def verify_list(manifest, base):
    for row in manifest.read_text(encoding="utf-8").splitlines():
        expected, name = row.split("  ", 1)
        file = base / name
        check(file.is_file(), "Missing file " + str(file))
        digest = sha256()
        with file.open("rb") as stream:
            for buf in iter(lambda: stream.read(1024*1024), b""):
                digest.update(buf)
        check(digest.hexdigest() == expected, "SHA-256 mismatch for " + str(file))


verify_list(root / "SHA256SUMS", root)
if (root / "coloring-endpoint.zip").is_file():
    check(sha256((root / "coloring-endpoint.zip").read_bytes()).hexdigest() ==
          "e91aac8404fb77cedc6cfab9e3a29db161f6f993ffd9f2f9fb92b9739bcb2536",
          "Wrong source release")
else:
    project = root.parent / "lean"
    verify_list(root / "SOURCE_SHA256SUMS", project)
    check((project / "comparator.json").read_bytes() == (root / "inputs/targets.json").read_bytes(),
          "The source checkout uses a different Comparator configuration")
    print("Verified the Lean 4.33.1 project against the source release manifest.")
for name in ["challenge/v2/targets.json", "arena33/targets.json"]:
    check((root / name).read_bytes() == (root / "inputs/targets.json").read_bytes(), name)
if args.compact:
    print("Verified compact Lean 4.33.1 evidence. Skipped the three large exports.")
else:
    verify_list(root / "inputs/EXPORT_SHA256SUMS", args.inputs or root / "inputs")
    print("Verified compact evidence and all three export hashes.")
for run in ["check", "verdict", "control"]:
    check((root / "stock" / (run + ".exit")).read_text().strip() == "1", run)
    log = (root / "stock" / (run + ".log")).read_text(encoding="utf-8")
    if run == "control":
        check("Challenge and solution theorem statement do not match: 'Endpoint.theoremA'" in log, run)
    else:
        check("at Nat.mod: (kernel) unknown constant 'Decidable.intro'" in log, run)
        check("lean4lean kernel rejected the solution" in log, run)
        for name in ["Lean paranoid", "nanoda", "con-leche", "con-ron", "Lean default"]:
            check(name+" kernel accepts the solution" in log, run)
print("Verified the stock incompatibility and the rejection of the altered challenge.")
subprocess.run([sys.executable, str(root / "arena33/verify-panel.py")], check=True)
