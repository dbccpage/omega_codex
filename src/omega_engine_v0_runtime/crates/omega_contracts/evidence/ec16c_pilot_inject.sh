#!/bin/bash
# EC-16c: the six EC-16b injections on the pilot's real files. Run from the anomalon root,
# with lake (Lean 4.33.0) on PATH, after a clean bind. Each injection is reverted; recovery
# is shown by `check` against the clean manifest (the same bytes as before the injection).
cd "$(git rev-parse --show-toplevel)"
G=omega_engine/crates_rs/target/release/evidence_gate
EV=omega_engine/crates_rs/omega_contracts/evidence
SPEC=$EV/observation_cost_pilot.evidence_spec.json
MAN=$EV/observation_cost_pilot.evidence_manifest.json
REC=omega_engine/evidence/observation_cost_pilot.obl04_record.json
A="--spec $SPEC --manifest $MAN"
L=omega_engine/evidence/priced_observation_lean/PricedObservation.lean
R=omega_engine/crates_rs/omega_wdp/src/observation_cost.rs
C=omega_engine_governance/contracts/contract_canonical_definitions/rust/omega_wdp/observation_cost.contract.yaml
K=$(mktemp -d)
mkdir -p $K
run() { echo "\$ evidence_gate $1"; $G $1 $A 2>&1 | grep -v '^OWED' | sed 's/expected \([0-9a-f]\{12\}\)[0-9a-f]*/expected \1…/g; s/manifest has \([0-9a-f]\{12\}\)[0-9a-f]*/manifest has \1…/g' | cut -c1-260; echo "exit ${PIPESTATUS[0]}"; }
sub() { python3 - "$1" "$2" "$3" <<'PY'
import sys
p, old, new = sys.argv[1:]
t = open(p, encoding="utf-8").read()
assert t.count(old) == 1, ("not unique", p, old)
open(p, "w", encoding="utf-8").write(t.replace(old, new))
PY
}
restore() { cp $K/manifest.json $MAN; cp $K/record.json $REC; }
cp $MAN $K/manifest.json; cp $REC $K/record.json
echo "## 0. clean"; run check
echo; echo "## 1. broken proof, name kept (V_le_wc, T4)"
cp $L $K/lean
python3 - $L <<'PY'
import sys,re
p=sys.argv[1]; t=open(p,encoding="utf-8").read()
i=t.index("theorem V_le_wc"); j=t.index(":= by", i)
t=t[:j]+":= by\n  exact sorry_free_break_here\n"+t[j+len(":= by"):]
open(p,"w",encoding="utf-8").write(t)
PY
run check; run bind
cp $K/lean $L; restore; echo "-- reverted"; run check
echo; echo "## 2. weakened hypothesis, proof still valid (adaptiveOpt_empty, T6)"
sub $L "theorem adaptiveOpt_empty (inst : Instance 0 k P A M) : adaptiveOpt inst = .fin 0 := rfl" "theorem adaptiveOpt_empty (inst : Instance 0 k P A M) (_ : True) : adaptiveOpt inst = .fin 0 := rfl"
run check; run bind
cp $K/lean $L; restore; echo "-- reverted"; run check
echo; echo "## 3a. Rust source edit"; cp $R $K/rust; sed -i '1i /// documented' $R; run check; cp $K/rust $R; echo "-- reverted"; run check
echo; echo "## 3b. contract edit"; cp $C $K/contract; sub $C "title: Priced observation cost" "title: Priced observation costs"; run check; cp $K/contract $C; echo "-- reverted"; run check
echo; echo "## 4. old manifest after Cargo.lock changed"; cp omega_engine/crates_rs/Cargo.lock $K/lock; echo "# lock note" >> omega_engine/crates_rs/Cargo.lock; run check
cp $K/lock omega_engine/crates_rs/Cargo.lock; echo "-- reverted (lock restored, the manifest is current again)"; run check
echo; echo "## 5. behavioural Rust mutation, names and files kept (global value max -> min)"
sub $R "if value > &best {" "if value < &best {"
run check; run bind
cp $K/rust $R; restore; echo "-- reverted"; run check
echo; echo "## 6. missing manifest"; mv $MAN $K/moved.json; run check; mv $K/moved.json $MAN; echo "-- reverted"; run check
