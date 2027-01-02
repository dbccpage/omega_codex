# Evidence gate injections (EC-16b)

AuthorityEffect: None. This note records how `evidence_gate` was proved: by
failing on each defect it exists to catch, naming the defect, and passing
again when the defect is reverted. A green run before and after shows only
that the gate is quiet.

## Review follow-up (2026-11-10)

The logs below are retained historical runs, not fresh proof of the repaired
gate. The current gate additionally refuses invented PASSED legs, incomplete
Lean exports/records, duplicate or empty obligation sets, missing Lean toolchain
pins, and external Lean imports whose closure it cannot bind. Correspondence
specs now require a nonempty `inputs` array naming the checker implementation
and its transitive data/code dependencies. To rerun the historical fixture,
add its correspondence script and consumed source files to that array before
binding a new manifest; preserve the old record separately.

Cached manifest provenance and completeness of declared correspondence inputs
remain trust assumptions. Hash agreement alone does not authenticate a run.
The observation-cost pilot still has 18 OWED legs; these checks neither supply
its Lean proof nor establish Rust/Lean equivalence. External Lake dependency
support remains open and fails closed until its closure is implemented.

## Two layers

1. **Hermetic tests.** `cargo test -p omega_contracts --test evidence_gate`
   runs the same six injections, plus a disallowed axiom and a new import,
   against a fake toolchain. They need no Lean and no network. 10 tests pass.
2. **Real Lean.** The injections below ran the `evidence_gate` binary against
   a scratch fixture: a Lean 4.33.0 package, a one-file Rust crate, a
   contract, a Codex pin and a stand-in correspondence script. The fixture is
   not committed. Its full text is below, so the run can be replayed.

Toolchain: Lean 4.33.0 (x86_64-unknown-linux-gnu, commit d8b18978),
rustc 1.97.0, cargo 1.97.0, Linux. Run on 2026-11-10 in a cloud session.

## What each injection shows

| # | Injection | `check` (cached manifest) | `bind` (rebuilds) | Reverted |
|---|---|---|---|---|
| 1 | Broken proof, name kept (`:= Nat.le_refl a`) | `STALE T1 lean.inputs: changed: lean/Pilot/Cost.lean` | `FAILED T1 lean: LEAN_BUILD_FAILED exit 1` | PASS |
| 2 | Weakened hypothesis, proof still valid | `STALE T1 lean.inputs` | `FAILED T1 lean: STATEMENT_CHANGED expected b2f86f9b…` | PASS |
| 3 | Rust source edit / contract edit | `STALE T1 rust_sources: changed: src/lib.rs` / `STALE T1 contracts: changed: contracts/cost.contract.yaml` | not needed | PASS |
| 4 | Old manifest after `Cargo.lock` changed | `STALE - rust.cargo_lock: changed: Cargo.lock` | not needed | PASS |
| 5 | `a.max(b)` to `a.min(b)`, names and files kept | `STALE T1 rust_sources` | `FAILED T1 correspondence: CORRESPONDENCE_FAILED exit 1` | PASS |
| 6 | Manifest deleted | `MISSING - manifest` | not needed | PASS |

Extra: a theorem that uses `Classical.em` gives `FAILED T2 lean:
AXIOM_NOT_ALLOWED ["Classical.choice"]` when the spec allows only `propext`
and `Quot.sound`.

## What this does not show

- Injection 5's correspondence check is a fixture script that greps for
  `a.max(b)`. On the pilot, correspondence is OWED until OBL-04 states its
  method and finite family F. Until then, the pilot shows only the STALE half
  of injection 5.
- The pilot has no Lean theorem yet (OBL-03, CODEX-C), so its manifest
  records every `lean` status as OWED. `check` reports 18 OWED lines and
  passes; `--require-complete` refuses them.
- `build_log_sha256` records one build. Lake prints timings, so it differs
  between binds and is not recomputed by `check`.
- The gate binds bytes. Whether a statement says what the Codex means is a
  human review.

## Fixture

```text
lean/lakefile.toml      name = "pilot", defaultTargets = ["Pilot"], [[lean_lib]] name = "Pilot"
lean/Pilot.lean         import Pilot.Cost
evidence/EvidenceExport.lean   copy of omega_contracts/evidence/EvidenceExport.lean
src/lib.rs              pub fn global(a: u32, b: u32) -> u32 { a.max(b) }
Cargo.toml              [package] name = "pilot", version = "0.1.0"; Cargo.lock from `cargo generate-lockfile --offline`
contracts/cost.contract.yaml   contract_id: urn:omega:rust:pilot:cost:v1.0.0
codex_pin.json          {"codex": {"commit": "fixture", "claims": ["FIXTURE"], "files": []}}
```

`lean/Pilot/Cost.lean`:

```lean
namespace Pilot.Cost
/-- Fixture stand-in for a cost bound. -/
theorem suite_cost_le (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := Nat.le_succ_of_le h
/-- Fixture theorem that depends on `Classical.choice`, for the axiom injection. -/
theorem uses_choice (p : Prop) : p ∨ ¬p := Classical.em p
end Pilot.Cost
```

`corr.sh`:

```sh
#!/bin/sh
# Fixture stand-in for OBL-04: Rust global() must take the max, as the Lean model does.
if grep -q 'a.max(b)' "$1"; then echo '{"agrees": true}' > "$2"; exit 0; else echo '{"agrees": false}' > "$2"; exit 1; fi
```

`evidence/spec.json`:

```json
{
  "schema": "omega.evidence_spec.v1",
  "operation": "fixture/cost",
  "codex_pin": "codex_pin.json",
  "rust": {
    "workspace_manifest": "Cargo.toml",
    "cargo_lock": "Cargo.lock",
    "package": "pilot",
    "profile": "release"
  },
  "allowed_axioms": [
    "propext",
    "Quot.sound"
  ],
  "lean_export_script": "evidence/EvidenceExport.lean",
  "obligations": [
    {
      "id": "T1",
      "contracts": [
        "contracts/cost.contract.yaml"
      ],
      "rust_sources": [
        "src/lib.rs"
      ],
      "lean": {
        "package_dir": "lean",
        "module": "Pilot.Cost",
        "theorem": "Pilot.Cost.suite_cost_le",
        "expected_statement_sha256": "b2f86f9b4e4322c454d526b8ac85759a931862af24d6b5bb996706d769d04e7f"
      },
      "correspondence": {
        "command": [
          "sh",
          "corr.sh",
          "src/lib.rs",
          "evidence/corr.json"
        ],
        "record": "evidence/corr.json"
      }
    }
  ]
}
```

`inject.sh` (run from the fixture root, with `lake` on `PATH`):

```bash
#!/bin/bash
# Real-Lean injections for EC-16b, run in the scratch fixture tree.
G=${EVIDENCE_GATE:-evidence_gate}
A="--spec evidence/spec.json --manifest evidence/manifest.json"
run() { echo "\$ evidence_gate $1"; $G $1 $A 2>&1 | grep -v '^OWED'; echo "exit ${PIPESTATUS[0]}"; }
L=lean/Pilot/Cost.lean; R=src/lib.rs
echo "## 0. clean"; run bind; run check
cp evidence/manifest.json /tmp/clean_manifest.json
echo; echo "## 1. broken proof, name kept"; sed -i 's/:= Nat.le_succ_of_le h/:= Nat.le_refl a/' $L; run check; run bind
sed -i 's/:= Nat.le_refl a/:= Nat.le_succ_of_le h/' $L; echo "-- reverted"; run bind
echo; echo "## 2. weakened hypothesis"; sed -i 's/(h : a ≤ b) : a ≤ b + 1 := Nat.le_succ_of_le h/(h : a ≤ b + 1) : a ≤ b + 2 := Nat.le_succ_of_le h/' $L; run check; run bind
sed -i 's/(h : a ≤ b + 1) : a ≤ b + 2 := Nat.le_succ_of_le h/(h : a ≤ b) : a ≤ b + 1 := Nat.le_succ_of_le h/' $L; echo "-- reverted"; run bind
echo; echo "## 3a. Rust source edit"; sed -i '1i /// documented' $R; run check; sed -i '1d' $R; echo "-- reverted"; run check
echo; echo "## 3b. contract edit"; sed -i 's/v1.0.0/v1.0.1/' contracts/cost.contract.yaml; run check; sed -i 's/v1.0.1/v1.0.0/' contracts/cost.contract.yaml; echo "-- reverted"; run check
echo; echo "## 4. old manifest"; cp evidence/manifest.json /tmp/new_manifest.json; echo "# lock note" >> Cargo.lock; run bind; cp /tmp/new_manifest.json evidence/manifest.json; run check
sed -i '$d' Cargo.lock; echo "-- reverted (lock restored, old manifest current again)"; run check
echo; echo "## 5. behavioural Rust mutation, names and files kept"; sed -i 's/a.max(b)/a.min(b)/' $R; run check; run bind
sed -i 's/a.min(b)/a.max(b)/' $R; echo "-- reverted"; run bind
echo; echo "## 6. missing manifest"; mv evidence/manifest.json /tmp/kept.json; run check; mv /tmp/kept.json evidence/manifest.json; echo "-- reverted"; run check
```

## Log

```text
## 0. clean
$ evidence_gate bind
evidence_gate: wrote evidence/manifest.json
evidence_gate: PASS (0 owed)
exit 0
$ evidence_gate check
evidence_gate: PASS (0 owed)
exit 0

## 1. broken proof, name kept
$ evidence_gate check
STALE T1 lean.inputs: changed: lean/Pilot/Cost.lean
evidence_gate: REFUSED (1 findings, 0 owed)
exit 1
$ evidence_gate bind
evidence_gate: wrote evidence/manifest.json
FAILED T1 lean: LEAN_BUILD_FAILED exit 1
evidence_gate: REFUSED (1 findings, 0 owed)
exit 1
-- reverted
$ evidence_gate bind
evidence_gate: wrote evidence/manifest.json
evidence_gate: PASS (0 owed)
exit 0

## 2. weakened hypothesis
$ evidence_gate check
STALE T1 lean.inputs: changed: lean/Pilot/Cost.lean
evidence_gate: REFUSED (1 findings, 0 owed)
exit 1
$ evidence_gate bind
evidence_gate: wrote evidence/manifest.json
FAILED T1 lean: STATEMENT_CHANGED expected b2f86f9b4e4322c454d526b8ac85759a931862af24d6b5bb996706d769d04e7f
FAILED T1 lean.statement_sha256: STATEMENT_CHANGED expected b2f86f9b4e4322c454d526b8ac85759a931862af24d6b5bb996706d769d04e7f, manifest has bc304b16613eda3e6b54121f41822fc066878a778ca6a3015f83baf0b1a98f60
evidence_gate: REFUSED (2 findings, 0 owed)
exit 1
-- reverted
$ evidence_gate bind
evidence_gate: wrote evidence/manifest.json
evidence_gate: PASS (0 owed)
exit 0

## 3a. Rust source edit
$ evidence_gate check
STALE T1 rust_sources: changed: src/lib.rs
evidence_gate: REFUSED (1 findings, 0 owed)
exit 1
-- reverted
$ evidence_gate check
evidence_gate: PASS (0 owed)
exit 0

## 3b. contract edit
$ evidence_gate check
STALE T1 contracts: changed: contracts/cost.contract.yaml
evidence_gate: REFUSED (1 findings, 0 owed)
exit 1
-- reverted
$ evidence_gate check
evidence_gate: PASS (0 owed)
exit 0

## 4. old manifest
$ evidence_gate bind
evidence_gate: wrote evidence/manifest.json
evidence_gate: PASS (0 owed)
exit 0
$ evidence_gate check
STALE - rust.cargo_lock: changed: Cargo.lock
evidence_gate: REFUSED (1 findings, 0 owed)
exit 1
-- reverted (lock restored, old manifest current again)
$ evidence_gate check
evidence_gate: PASS (0 owed)
exit 0

## 5. behavioural Rust mutation, names and files kept
$ evidence_gate check
STALE T1 rust_sources: changed: src/lib.rs
evidence_gate: REFUSED (1 findings, 0 owed)
exit 1
$ evidence_gate bind
evidence_gate: wrote evidence/manifest.json
FAILED T1 correspondence: CORRESPONDENCE_FAILED exit 1
evidence_gate: REFUSED (1 findings, 0 owed)
exit 1
-- reverted
$ evidence_gate bind
evidence_gate: wrote evidence/manifest.json
evidence_gate: PASS (0 owed)
exit 0

## 6. missing manifest
$ evidence_gate check
MISSING - manifest: evidence/manifest.json: No such file or directory (os error 2)
evidence_gate: REFUSED (1 findings, 0 owed)
exit 1
-- reverted
$ evidence_gate check
evidence_gate: PASS (0 owed)
exit 0
```

## Decisions (author, 2026-11-10)

- `release-verification.yml` runs `evidence_gate check --require-complete` on the
  pilot. A release refuses while any pilot evidence is OWED, and while the
  manifest was bound on a different toolchain than the release runner's.
- The pilot spec allows `propext`, `Quot.sound` and `Classical.choice`.
  `Classical.choice` is allowed because the pilot's Lean is not Genesis-pinned code.

## EC-16c: the pilot bound, and the six injections on its real files (2026-11-10)

The pilot's spec now names, per obligation, the Lean theorems of omega_codex `0f545f28`
`PricedObservation` (45 theorems over T0 to T7 and EXE, each with the Codex table's
statement digest) and the OBL-04 correspondence command
([`obl04_correspondence.md`](obl04_correspondence.md)). `evidence_gate bind` gives
`PASS (0 owed)`: every obligation has structural RESOLVED, lean PASSED and correspondence
PASSED. Every theorem's axioms are within `{propext, Quot.sound}`. `replay` stays
`NOT_IN_BUILD_MANIFEST` (RPL-01).

Two gate changes came with it:

- `lean` takes a list, `theorems: [{name, expected_statement_sha256}]`, because T0, T3,
  T5, T6, T7 and EXE each need several theorems. The leg passes only when every theorem
  builds, exports, matches its digest and stays within the allowed axioms.
- `EvidenceExport.lean` now prints the statement by the Codex table's method: the output
  of `#check @name` with `pp.fullNames true`, from `lean` on a scratch file that starts
  `import <Module>`, with whitespace runs collapsed. So `expected_statement_sha256` is the
  digest omega_codex publishes (`docs/priced_observation_statement_digests.json`, vendored
  as `omega_engine/evidence/priced_observation_lean/statement_digests.codex.json`), not one
  this gate computed for itself. The fixture digest `b2f86f9b…` in the historical log above
  was computed by the old method (`toString` of the type) and no longer applies.

Script: [`ec16c_pilot_inject.sh`](ec16c_pilot_inject.sh). Full log:
[`ec16c_pilot_injections.txt`](ec16c_pilot_injections.txt). Toolchain: Lean 4.33.0
(commit `d8b18978`), rustc 1.97.0, Linux cloud session. Each line below is one of nine
identical findings, one per obligation, unless it says otherwise.

| # | Injection on the pilot's files | `check` (cached manifest) | `bind` (rebuilds) | Reverted |
|---|---|---|---|---|
| 1 | Broken proof of `V_le_wc` (T4), name kept | `STALE <id> lean.inputs` and `correspondence.inputs`: `PricedObservation.lean` | `FAILED <id> lean: LEAN_BUILD_FAILED exit 1`; correspondence `VENDORED_SOURCE_CHANGED`, so `FAILED <id> correspondence` | PASS |
| 2 | Extra hypothesis `(_ : True)` on `adaptiveOpt_empty` (T6); the proof still checks | `STALE <id> lean.inputs` | `FAILED T6 lean: STATEMENT_CHANGED OmegaCodex.PricedObservation.adaptiveOpt_empty expected 19e28832…` (T6 only); correspondence `VENDORED_SOURCE_CHANGED` | PASS |
| 3a | Doc line added to `omega_wdp/src/observation_cost.rs` | `STALE <id> rust_sources` and `correspondence.inputs` | not needed | PASS |
| 3b | `observation_cost.contract.yaml` title edited | `STALE <id> contracts` | not needed | PASS |
| 4 | The manifest bound before a `Cargo.lock` edit | `STALE - rust.cargo_lock` (one finding) | not needed | PASS |
| 5 | `global_value`: `max` swapped for `min`, every name and file kept | `STALE <id> rust_sources` | OBL-04 runs: `obl04_correspondence: FAILED (376306 instances, 158143 disagree)`, so `FAILED <id> correspondence: CORRESPONDENCE_FAILED exit 1` | PASS |
| 6 | Manifest deleted | `MISSING - manifest` (one finding) | not needed | PASS |

Recovery was shown by `check` against the clean manifest after each file was restored. The
clean manifest's bytes are what the reverted tree binds to.

What this does not show:

- That the 45 statements say what section 14.6 means. That was a human review in OBL-03.
- Anything about Rust outside OBL-04's declared families.
- A Windows bind. The committed manifest was bound on Linux, so `check` on another host
  reports `STALE - rust.rustc_vv` and `rust.package_closure` until it is rebound there.
- The release workflow step (#1579) running `--require-complete` against this manifest.
  Nothing is owed now, but that step runs on Windows and refuses a manifest bound on another
  toolchain, so it passes only after a rebind on the release host. This PR does not run it.
