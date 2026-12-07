#!/usr/bin/env bash
# Fill the .lake/packages folder of a Lake package under formalization/ with APFS clones of an
# existing build of the same dependency revisions, so that nothing is downloaded or rebuilt.
#
# Usage: ci/seed-lake-packages.sh <package folder> <seed>
#
# <seed> is a checkout of diamond-integral whose .lake holds a complete build: its own modules in
# .lake/build and the other dependencies in .lake/packages, all at the revisions pinned in the
# package's lake-manifest.json. The clones take no extra disk space (cp -c, APFS only). If the
# package is already seeded, or the seed is missing or at other revisions, nothing is copied and
# Lake fetches and builds the dependencies itself.
set -euo pipefail

pkg=$1
seed=$2
dest="$pkg/.lake/packages"

if [ -d "$dest/mathlib" ]; then
  echo "Dependencies already present in $pkg."
  exit 0
fi
if [ ! -d "$seed/.lake/packages/mathlib" ] || [ ! -d "$seed/.lake/build" ]; then
  echo "No seed build found; Lake will fetch and build the dependencies."
  exit 0
fi

# Every git dependency of the manifest must be in the seed at the pinned revision.
if ! python3 - "$pkg/lake-manifest.json" "$seed" <<'PY'
import json
import subprocess
import sys
from pathlib import Path

manifest = json.load(open(sys.argv[1]))
seed = Path(sys.argv[2])
bad = []
for entry in manifest["packages"]:
    if entry["type"] != "git":
        continue
    name = entry["name"].strip("«»")
    folder = seed if name == "diamond_integral" else seed / ".lake" / "packages" / name
    rev = subprocess.run(["git", "-c", "safe.directory=*", "-C", str(folder), "rev-parse", "HEAD"],
                         capture_output=True, text=True).stdout.strip()
    if rev != entry["rev"]:
        bad.append(f"{name}: seed at {rev or 'nothing'}, manifest pins {entry['rev']}")
if bad:
    print("The seed does not match the manifest:\n  " + "\n  ".join(bad))
    sys.exit(1)
PY
then
  echo "Lake will fetch and build the dependencies."
  exit 0
fi

# Copy into a temporary folder and move it into place only when every copy succeeded, so that a
# failure (for example a seed file this account cannot read) leaves no partial .lake/packages.
tmp="$dest.partial"
rm -rf "$tmp"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp"
for p in "$seed/.lake/packages"/*; do
  cp -c -R "$p" "$tmp/"
done
# The seed checkout itself is the diamond_integral package; its own .lake/packages is not copied.
mkdir -p "$tmp/diamond_integral/.lake"
for e in "$seed"/.[!.]* "$seed"/*; do
  [ "$(basename "$e")" = .lake ] && continue
  cp -c -R "$e" "$tmp/diamond_integral/"
done
cp -c -R "$seed/.lake/build" "$tmp/diamond_integral/.lake/"
mv "$tmp" "$dest"
trap - EXIT
echo "Seeded the dependencies of $pkg."
