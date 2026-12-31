#!/usr/bin/env bash
# Build API documentation for the modules of this project only. Names and modules coming from
# dependencies link to the Mathlib documentation. The project must already be built.
# The result is in `.lake/build/doc`.
set -euo pipefail
cd "$(dirname "$0")/.."

repo="https://github.com/${GITHUB_REPOSITORY:-dan323/TopologicalAlgebra}"
rev="${GITHUB_SHA:-$(git rev-parse HEAD)}"
version="$(cut -d: -f2 lean-toolchain)"

# Add doc-gen4 for the duration of this script only.
backup="$(mktemp -d)"
cp lakefile.toml lake-manifest.json "$backup"
trap 'cp "$backup/lakefile.toml" "$backup/lake-manifest.json" .; rm -rf "$backup"' EXIT
printf '\n[[require]]\nscope = "leanprover"\nname = "doc-gen4"\nrev = "%s"\n' "$version" >> lakefile.toml
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4

git -C .lake/packages/doc-gen4 checkout -q .
git -C .lake/packages/doc-gen4 apply "$PWD/scripts/doc-gen4-mathlib-links.patch"
lake build doc-gen4
docgen="$PWD/.lake/packages/doc-gen4/.lake/build/bin/doc-gen4"

rm -rf .lake/build/doc .lake/build/api-docs.db*
for file in TopologicalAlgebra.lean $(find TopologicalAlgebra -name '*.lean' | sort); do
  module="${file%.lean}"
  lake env "$docgen" single --build .lake/build "${module//\//.}" api-docs.db "$repo/blob/$rev/$file"
done
lake env "$docgen" bibPrepass --none --build .lake/build
lake env "$docgen" fromDb --build .lake/build .lake/build/api-docs.db
