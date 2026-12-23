#!/usr/bin/env python3
"""Light check of the Lean packages under formalization/, without building them.

Run on pull requests, where a GitHub-hosted runner cannot build the dependencies. It fails if a
tracked Lean file contains `sorry`, `admit`, `native_decide` or an `axiom` declaration outside
comments, or if a lake-manifest.json pins one of the shared dependencies at another revision.
The full check (build and axiom audit) runs on pushes to main.

Usage, from the repository root: python3 ci/lean_light_check.py
"""
import json
import re
import subprocess
import sys
from pathlib import Path

# The pins of Fourier-ACVF release v1.1.1 (commit c3afe73; the same as v1.0.0), used by all packages of the
# repository, and Fourier-ACVF itself at that release. hilbert-mathlib is at a later commit, which
# only adds modules.
PINS = {
    "mathlib": "56a005855ea17e0b0958f73ec801ae140b0a1679",
    "acvf_qe": "1018f7a36f0c2435e9146915ef7a0f60ba19dbd4",
    "hilbert-mathlib": "cc6cace1f1b0b1319259318269ae39a800ad93a8",
    "special_transformations": "37e4dfacb293f38db28b2d8eca46a285eead3127",
    "integration_in_acvf": "7238c3863ef7ea65ab3c21bcb0982be4cac9728f",
    "fubini_theorems": "5b547c1ab198c59ca380993afb3a779579696a80",
    "diamond_integral": "3924de213bae694a226810b5ee5aa0db8d208dec",
    "fourier_acvf": "c3afe73eca49bbbb3998ec30045553792d5333d3",
}

FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b")
AXIOM = re.compile(r"^\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable|unsafe)\s+)*axiom\b", re.M)


def strip_comments(text: str) -> str:
    """Remove nested block comments and line comments, keeping line breaks."""
    out = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def tracked(pattern: str) -> list[Path]:
    names = subprocess.check_output(["git", "ls-files", "-z", "--", pattern]).split(b"\0")
    return [Path(n.decode()) for n in names if n]


def main() -> None:
    problems = []
    for path in tracked("formalization/*.lean"):
        code = strip_comments(path.read_text())
        for n, line in enumerate(code.splitlines(), 1):
            if FORBIDDEN.search(line) or AXIOM.match(line):
                problems.append(f"{path}:{n}: {line.strip()}")
    for path in tracked("formalization/*lake-manifest.json"):
        for entry in json.loads(path.read_text())["packages"]:
            name = entry["name"].strip("«»")
            if entry.get("type") == "git" and name in PINS and entry["rev"] != PINS[name]:
                problems.append(f"{path}: {name} at {entry['rev']}, expected {PINS[name]}")
    if problems:
        print("Light check failed:\n  " + "\n  ".join(problems))
        sys.exit(1)
    print("Light check passed: no sorry, admit, native_decide or axiom; manifests keep the pins.")


if __name__ == "__main__":
    main()
