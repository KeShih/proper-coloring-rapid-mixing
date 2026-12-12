"""Require the original input hashes, the expected program list, and acceptance by every checker."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
log = (root / 'panel.log').read_text(encoding='utf-8')
if (root / 'panel.exit').read_text().strip() != "0":
    sys.exit("Comparator did not exit successfully")
if (root / 'control.exit').read_text().strip() != "0":
    sys.exit("Nat.mod control did not exit successfully")
expected = {
    "/mnt/input/targets.json": "9ae6ae8483652453b9a8ac980d8ea3e8f3c952463be8cab7f9e758ec1f0c4929",
    "/mnt/input/question.ndjson": "0e702238cd5cad4d62cbc50c8ecc5be6364614facf54a17fb35410683f63a095",
    "/mnt/input/complete.ndjson": "d402de6561d5c55686c806e82429426a8f8d25d515d699fb4a3c8df78a008a3b",
    "panel.json": "f000833d7adbaff96cd8dffe35cf20bcb03a21cff3905596c534342b87496b3e",
}
for filename, digest in expected.items():
    if digest+"  "+filename not in log.splitlines():
        sys.exit("Unexpected input hash for "+filename)
config = subprocess.check_output([sys.executable, str(root/'make-config.py'), str(root/'targets.json')])
if config != (root / 'panel.json').read_bytes():
    sys.exit("The comparator configuration differs")
names = set(json.loads(config)["external_kernels"]) | {"Lean default"}
lines = log.splitlines()
for checker in sorted(names):
    if lines.count(checker+" kernel accepts the solution") != 1:
        sys.exit("Missing acceptance by "+checker)
    print("Accepted by",checker)
if "Your solution is okay!" not in lines or "Sandbox disabled" in log or "rejected the solution" in log:
    sys.exit("Unexpected comparator result")
print("Verified the three targets, recorded input hashes and all six acceptance messages.")
