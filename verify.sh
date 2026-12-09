#!/usr/bin/env bash

set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"

export LC_ALL=C

AUDIT_LOG=$(mktemp)
trap 'rm -f "$AUDIT_LOG"' EXIT

echo "=== TOOLCHAIN ==="

cat lean-toolchain
lean --version
lake --version

echo "=== SOURCE INTEGRITY ==="

sha256sum -c SHA256SUMS.txt

MANIFEST_BEFORE=$(sha256sum lake-manifest.json | cut -d' ' -f1)

echo "=== INSTALL PINNED DEPENDENCIES ==="

lake exe cache get

echo "=== CHECK DEPENDENCY REVISIONS ==="

python3 - <<'PY'
import json
import subprocess
from pathlib import Path

manifest = json.loads(Path("lake-manifest.json").read_text())

for package in manifest["packages"]:
    directory = Path(".lake/packages") / package["name"]
    actual = subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"],
        text=True
    ).strip()

    if actual != package["rev"]:
        raise RuntimeError(
            f'{package["name"]}: revision mismatch'
        )

    print(f'PASS: {package["name"]} {actual}')
PY

echo "=== BUILD FORMAL PROOF ==="

/usr/bin/time -v lake build

echo "=== AXIOM AUDIT ==="

/usr/bin/time -v lake env lean AxiomAudit.lean \
    2>&1 | tee "$AUDIT_LOG"

echo "=== VALIDATE AXIOM DEPENDENCIES ==="

python3 - "$AUDIT_LOG" <<'PY'
import re
import sys
from pathlib import Path

expected = {
    "square_cover",
    "square_lower_bound",
    "witness_cover",
    "witness_lower_bound",
    "p2_exact_attainment",
    "at_most_four_strictly_better",
    "no_at_most_four_attainment",
    "five_witness_is_cardinality_minimal",
}

allowed = {
    "propext",
    "Classical.choice",
    "Quot.sound",
}

text = Path(sys.argv[1]).read_text()

matches = re.findall(
    r"'P2ExactAttainment\.(\w+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    text,
    flags=re.DOTALL,
)

verified = set()

for theorem, raw_axioms in matches:
    axioms = {
        x.strip()
        for x in raw_axioms.split(",")
        if x.strip()
    }

    if theorem not in expected:
        raise RuntimeError(f"Unexpected theorem: {theorem}")

    if theorem in verified:
        raise RuntimeError(f"Duplicate audit: {theorem}")

    if not axioms <= allowed:
        raise RuntimeError(
            f"{theorem}: unexpected axioms {axioms - allowed}"
        )

    verified.add(theorem)
    print(f"PASS: {theorem}")

if verified != expected:
    raise RuntimeError(
        f"Missing audit results: {expected - verified}"
    )

print(f"AXIOM AUDIT: PASS ({len(verified)}/{len(expected)})")
PY

echo "=== VERIFY MANIFEST UNCHANGED ==="

MANIFEST_AFTER=$(sha256sum lake-manifest.json | cut -d' ' -f1)

test "$MANIFEST_BEFORE" = "$MANIFEST_AFTER"

echo "=== VERIFY SOURCE UNCHANGED ==="

sha256sum -c SHA256SUMS.txt

echo
echo "============================================"
echo "P2 EXACT ATTAINMENT AND MINIMALITY: PASS"
echo "============================================"
