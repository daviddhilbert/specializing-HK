#!/usr/bin/env bash
# Compiles the papers from a clean checkout. Fails when one does not compile, or has an undefined
# reference or citation, or a label that is defined twice. The PDFs are written to a temporary
# folder; the committed PDFs are not touched.
#
# Needs latexmk and pdflatex (TeX Live). Used by .github/workflows/paper.yml.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${PAPER_OUT:-$(mktemp -d)}"
names=(specializing-hk uniform-integration motivic-fourier)

for name in "${names[@]}"; do
  (cd "$root/paper" && latexmk -pdf -interaction=nonstopmode -halt-on-error \
     -file-line-error -output-directory="$out" "$name.tex") || {
    echo "::error::paper/$name.tex does not compile"
    exit 1
  }

  if ! test -s "$out/$name.pdf"; then
    echo "::error::paper/$name.tex produced no PDF"
    exit 1
  fi

  if grep -E 'LaTeX Warning: (Reference|Citation) .* undefined|There were undefined references|multiply.defined' \
       "$out/$name.log"; then
    echo "::error::paper/$name.tex has an undefined reference or citation, or a label defined twice"
    exit 1
  fi

  pages="$(grep -o 'Output written on [^(]*([0-9]* pages' "$out/$name.log" | grep -o '[0-9]* pages' || true)"
  echo "ok      paper/$name.tex ($pages)"
done
