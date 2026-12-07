#!/usr/bin/env bash
# Fill the .lake/packages folder of a Lake package under formalization/ with APFS clones of an
# existing build of the same dependency revisions, so that nothing is downloaded or rebuilt.
#
# Usage: ci/seed-lake-packages.sh <package folder> <seed>
#
# A package that requires another package of this repository by path (Section 3 requires
# Section 2, and so on) shares that package's dependency build: its .lake/packages is cloned from
# the required package's, which must be seeded (and is best built) first. Two builds of the same
# revisions produce different .olean files, and Lake rejects a mixture.
#
# Otherwise <seed> is a checkout of diamond-integral whose .lake holds a complete build: its own
# modules in .lake/build and the other dependencies in .lake/packages, all at the revisions pinned
# in the package's lake-manifest.json. If the seed is missing or at other revisions, nothing is
# copied and Lake fetches and builds the dependencies itself.
#
# The clones take no extra disk space (cp -c, APFS only). A package already seeded is left as it is.
set -euo pipefail

pkg=$1
seed=$2
dest="$pkg/.lake/packages"

if [ -d "$dest/mathlib" ]; then
  echo "Dependencies already present in $pkg."
  exit 0
fi

# The first path requirement of the lakefile, if any.
dep=$(python3 - "$pkg/lakefile.toml" <<'PY'
import re
import sys

text = open(sys.argv[1]).read()
for block in text.split("[[require]]")[1:]:
    block = block.split("[[")[0]
    path = re.search(r'^\s*path\s*=\s*"([^"]+)"', block, re.M)
    if path:
        print(path.group(1))
        break
PY
)
if [ -n "$dep" ]; then
  case "$dep" in
    /*) src="$dep/.lake/packages" ;;
    *) src="$pkg/$dep/.lake/packages" ;;
  esac
  if [ ! -d "$src/mathlib" ]; then
    echo "$pkg requires $dep by path, whose dependencies are not seeded; seed and build it first."
    exit 1
  fi
  mode=package
elif [ -d "$seed/.lake/packages/mathlib" ] && [ -d "$seed/.lake/build" ]; then
  src="$seed/.lake/packages"
  mode=diamond
else
  echo "No seed build found; Lake will fetch and build the dependencies."
  exit 0
fi

# Every git dependency of the manifest must be in the source at the pinned revision.
if ! python3 - "$pkg/lake-manifest.json" "$src" "$mode" "$seed" <<'PY'
import json
import subprocess
import sys
from pathlib import Path

manifest = json.load(open(sys.argv[1]))
src, mode, seed = Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4])
bad = []
for entry in manifest["packages"]:
    if entry["type"] != "git":
        continue
    name = entry["name"].strip("«»")
    folder = seed if mode == "diamond" and name == "diamond_integral" else src / name
    rev = subprocess.run(["git", "-c", "safe.directory=*", "-C", str(folder), "rev-parse", "HEAD"],
                         capture_output=True, text=True).stdout.strip()
    if rev != entry["rev"]:
        bad.append(f"{name}: seed at {rev or 'nothing'}, manifest pins {entry['rev']}")
if bad:
    print("The seed does not match the manifest:\n  " + "\n  ".join(bad))
    sys.exit(1)
PY
then
  if [ "$mode" = package ]; then
    echo "$pkg must use the dependency build of $dep, which does not match its manifest."
    exit 1
  fi
  echo "Lake will fetch and build the dependencies."
  exit 0
fi

# Copy into a temporary folder and move it into place only when every copy succeeded, so that a
# failure (for example a seed file this account cannot read) leaves no partial .lake/packages.
tmp="$dest.partial"
rm -rf "$tmp"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp"
for p in "$src"/*; do
  cp -c -R "$p" "$tmp/"
done
if [ "$mode" = diamond ]; then
  # The seed checkout itself is the diamond_integral package; its own .lake/packages is not copied.
  mkdir -p "$tmp/diamond_integral/.lake"
  for e in "$seed"/.[!.]* "$seed"/*; do
    [ "$(basename "$e")" = .lake ] && continue
    cp -c -R "$e" "$tmp/diamond_integral/"
  done
  cp -c -R "$seed/.lake/build" "$tmp/diamond_integral/.lake/"
fi
mv "$tmp" "$dest"
trap - EXIT
echo "Seeded the dependencies of $pkg."
