#!/usr/bin/env python3
"""Axiom audit for the Lean packages under formalization/.

Fails if any declaration of a package's library depends on an axiom other than
propext, Classical.choice and Quot.sound (so `sorry` and `native_decide` are
caught too). Every constant of every module under the library's root module is
checked, not only the paper-facing statements.

Usage, after `lake build` in each package, from the repository root:

    python3 ci/axiom_audit.py "formalization/paper I/section 2" ...

For each package folder the root module is read from its lakefile.toml (the
`roots` of the library named in `defaultTargets`), and a small Lean file that
imports it is elaborated with `lake lean` in that folder. (`lake env lean` does
not work for the later sections: their modules share the root `SpecializingHK`
with Section 2, and Lean looks a module up only in the first `LEAN_PATH` entry
that holds its root folder. `lake lean` passes the imports to Lean explicitly.)
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWED = ("propext", "Classical.choice", "Quot.sound")

LEAN = r'''import Lean
import {root}
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [{allowed}]
  let pfx : Name := `{root}
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut bad : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if pfx.isPrefixOf mod then
      modules := modules + 1
      for c in env.header.moduleData[i]!.constNames do
        checked := checked + 1
        for a in (← collectAxioms c) do
          unless allowed.contains a do
            bad := bad.push s!"{{c}} uses {{a}}"
  if modules == 0 then
    throwError "axiom audit: no modules found under {{pfx}}"
  unless bad.isEmpty do
    throwError "axiom audit failed for {{pfx}}:\n{{"\n".intercalate bad.toList}}"
  logInfo m!"axiom audit: {{checked}} declarations in {{modules}} modules under {{pfx}} use only {allowed_text}"
'''


def root_module(package: Path) -> str:
    text = (package / "lakefile.toml").read_text()
    target = re.search(r'defaultTargets\s*=\s*\[\s*"([^"]+)"', text)
    if not target:
        raise SystemExit(f"{package}: no defaultTargets in lakefile.toml")
    for block in text.split("[[lean_lib]]")[1:]:
        name = re.search(r'^\s*name\s*=\s*"([^"]+)"', block, re.M)
        roots = re.search(r'^\s*roots\s*=\s*\[\s*"([^"]+)"', block, re.M)
        if name and name.group(1) == target.group(1):
            return roots.group(1) if roots else name.group(1)
    raise SystemExit(f"{package}: library {target.group(1)} not found in lakefile.toml")


def audit(package: Path) -> bool:
    root = root_module(package)
    source = LEAN.format(
        root=root,
        allowed=", ".join(f"``{a}" for a in ALLOWED),
        allowed_text=", ".join(ALLOWED),
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(source)
        path = f.name
    result = subprocess.run(["lake", "lean", path], cwd=package,
                            capture_output=True, text=True)
    Path(path).unlink(missing_ok=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    return result.returncode == 0


def main() -> None:
    packages = [Path(p) for p in sys.argv[1:]]
    if not packages:
        raise SystemExit(__doc__)
    failed = [str(p) for p in packages if not audit(p)]
    if failed:
        raise SystemExit("axiom audit failed in: " + ", ".join(failed))


if __name__ == "__main__":
    main()
