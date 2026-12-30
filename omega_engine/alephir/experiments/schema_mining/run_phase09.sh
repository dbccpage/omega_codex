#!/usr/bin/env bash
# ALEPHIR_REFACTOR_009: reproduce the two held-out runs of `aleph-ir mine-schemas`.
# AuthorityEffect: None.
# Needs: Lean 4.35.0 on PATH, `lake build aleph-export-ir` and the frozen-split
# Aleph modules built in fm/lean, `cargo build --release` in src/alephir.
# Usage: run_phase09.sh WORKDIR
set -euo pipefail
W=${1:?workdir}
REPO=$(cd "$(dirname "$0")/../../../.." && pwd)
X=$REPO/fm/lean/.lake/build/bin/aleph-export-ir
B=$REPO/src/alephir/target/release/aleph-ir
SYS=$(lean --print-prefix)
SPLIT=$REPO/omega_engine/alephir/experiments/substitution_compression/corpus/split_manifest.json
mkdir -p "$W"/aleph/train "$W"/aleph/heldout "$W"/init

# 1. Frozen Aleph split (train/heldout rows of split_manifest.json; side rows and
#    export-too-large rows are not used).
python3 -I -c "
import json,sys
m=json.load(open(sys.argv[1]))
for k,v in m['modules'].items():
    if v['split'] in ('train','heldout') and v['status']=='exported': print(k, v['split'])
" "$SPLIT" | while read -r mod split; do
  f=${mod#Aleph.«}; f=${f%»}
  "$X" --pairs "$mod" "$REPO/fm/lean/.lake/build/lib/lean/Aleph/$f.olean" > "$W/aleph/$split/$f.jsonl" 2> "$W/aleph/$split/$f.receipt"
done
args=()
for f in "$W"/aleph/train/*.jsonl; do b=$(basename "$f" .jsonl); args+=(--train "$f" --train-source "$REPO/fm/lean/Aleph/$b.lean"); done
for f in "$W"/aleph/heldout/*.jsonl; do b=$(basename "$f" .jsonl); args+=(--heldout "$f" --heldout-source "$REPO/fm/lean/Aleph/$b.lean"); done
RULES=$REPO/src/alephir/tests/fixtures/phase09/rules.records.jsonl
"$B" mine-schemas "${args[@]}" --rules "$RULES" --out "$W/out_aleph" --limit 5 > "$W/aleph_report.json"

# 2. Init split: Init/Data/{Nat,Int,List}/*.olean of the toolchain, sorted by
#    module name, even index train, odd index held-out (frozen rule).
args=(); i=0
for f in $(cd "$SYS/lib/lean" && ls Init/Data/Nat/*.olean Init/Data/Int/*.olean Init/Data/List/*.olean | sort); do
  m=$(echo "${f%.olean}" | tr / .)
  "$X" --pairs "$m" "$SYS/lib/lean/$f" > "$W/init/$m.jsonl" 2> "$W/init/$m.receipt"
done
for f in $(ls "$W"/init/*.jsonl | sort); do
  m=$(basename "$f" .jsonl); src=$SYS/src/lean/$(echo "$m" | tr . /).lean
  if [ $((i % 2)) = 0 ]; then args+=(--train "$f" --train-source "$src"); else args+=(--heldout "$f" --heldout-source "$src"); fi
  i=$((i + 1))
done
"$B" mine-schemas "${args[@]}" --rules "$RULES" --out "$W/out_init" --limit 5 --egraph-node-budget 300000 > "$W/init_report.json"
echo "reports: $W/aleph_report.json $W/init_report.json"
