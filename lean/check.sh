#!/bin/bash
# Checks the Lean proofs in this folder: versions, no gaps, build, axioms, replay through the kernel.
# Needs elan (https://github.com/leanprover/elan) and, the first time, a connection for the compiled Mathlib.
# The last line is RESULT ALL LEAN CHECKS PASSED, or RESULT FAILED with the reason and exit code 1.
set -u -o pipefail
cd "$(dirname "$0")" || { echo "RESULT FAILED: folder not found"; exit 1; }
fail() { echo "RESULT FAILED: $1"; exit 1; }
MODULES="EntDefs EntForm EntFam EntArc EntKerA EntKerB EntMain EntBuilt EntThm EntContr EntToric"
MATHLIB=56a005855ea17e0b0958f73ec801ae140b0a1679
MAIN="kerA kerB in_span exists_N boundary_value contraction nine table_for_every_n table_for_five toric_general toric_nonneg conjecture_two_false"
LOG=$(mktemp -d) || fail "no temporary folder"

echo "== 1. Versions"
version=$(lean --version) || fail "Lean is not installed"
echo "$version"
want=$(sed 's/.*:v//' lean-toolchain)
case "$version" in *"version $want,"*) ;; *) fail "Lean is not version $want" ;; esac
grep -qF "rev = \"$MATHLIB\"" lakefile.toml || fail "Mathlib revision in lakefile.toml"
cp lake-manifest.json "$LOG/manifest.json" || fail "no lake-manifest.json"
lake exe cache get > "$LOG/cache.txt" 2>&1 || { tail -20 "$LOG/cache.txt"; fail "Mathlib could not be fetched"; }
cmp -s lake-manifest.json "$LOG/manifest.json" || fail "lake-manifest.json was changed by lake"
have=$(git -C .lake/packages/mathlib rev-parse HEAD) || fail "Mathlib revision cannot be read"
echo "Mathlib $have"
test "$have" = "$MATHLIB" || fail "Mathlib is not at the revision of lakefile.toml"

echo "== 2. No gaps in the source files"
test "$(ls Ent*.lean | sed 's/\.lean$//' | grep -vx EntAxioms | sort | xargs)" = "$(echo $MODULES | tr ' ' '\n' | sort | xargs)" || fail "list of files"
if grep -nEw 'sorry|admit|native_decide|unsafe|implemented_by|extern|opaque|csimp|skipKernelTC|axiom' Ent*.lean; then fail "a forbidden word in a source file"; fi
echo "no sorry, admit, native_decide, unsafe, implemented_by, extern, opaque, csimp, skipKernelTC, axiom"

echo "== 3. Build"
rm -rf .lake/build
lake build > "$LOG/build.txt" 2>&1 || { grep -A8 'error' "$LOG/build.txt" | head -40; fail "build"; }
if grep -n "declaration uses" "$LOG/build.txt"; then fail "a declaration uses sorry"; fi
for m in $MODULES; do grep -qF "\"$m\"" lakefile.toml || fail "$m is not in lakefile.toml"; done
echo "all $(echo $MODULES | wc -w | xargs) files built"

echo "== 4. Statements and axioms"
lake env lean EntAxioms.lean > "$LOG/axioms.txt" 2>&1 || { cat "$LOG/axioms.txt"; fail "EntAxioms.lean"; }
cat "$LOG/axioms.txt"
tr '\n' ' ' < "$LOG/axioms.txt" | grep -oE "'[^' ]*' depends on axioms: \[[^]]*\]" > "$LOG/lists.txt" || fail "no list of axioms"
test "$(wc -l < "$LOG/lists.txt" | xargs)" = "$(grep -c '^#print axioms' EntAxioms.lean)" || fail "number of axiom lists"
for t in $MAIN; do grep -q "^'BulkEntropy\.$t' " "$LOG/lists.txt" || fail "no axiom list for $t"; done
if sed 's/.*\[//; s/\]//' "$LOG/lists.txt" | tr ',' '\n' | tr -d ' ' | sort -u | grep -vxE 'propext|Classical\.choice|Quot\.sound'; then fail "another axiom is used"; fi
echo "axioms used: propext, Classical.choice, Quot.sound only"

echo "== 5. Replay through the kernel (leanchecker)"
for m in $MODULES; do lake env leanchecker "$m" || fail "replay of $m"; echo "replayed $m"; done
echo "RESULT ALL LEAN CHECKS PASSED"
