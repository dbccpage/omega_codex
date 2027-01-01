// Copies the engine's own files into the web app, byte for byte, and pins
// each copy by SHA-256 (UX-07, EXP-01). The web never authors these files:
//
// - lib/solve/fixtures/: the BS-05 ContextOutcome goldens that
//   omega_types writes, and lib/solve/cause_map.json, whose outcome rows are
//   read from OUTCOME_MAP in omega_types/src/context_outcome.rs.
// - lib/context/fixtures/: the pilot's evidence manifest, Codex pin and OBL-04
//   correspondence record, plus the recorded/ files written by the Rust
//   recorder test (see RECORDER below), which this script only pins.
//
// Run from the app root: node scripts/sync-engine-fixtures.mjs
// Then `npm test` checks every copy against its source and its pin.
// AuthorityEffect: None.
import { createHash } from "node:crypto";
import { copyFileSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const app = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const repo = path.resolve(app, "../..");
const sha = (p) => createHash("sha256").update(readFileSync(p)).digest("hex");

export const GOLDENS = "omega_engine/crates_rs/tests/omega_types/fixtures/context_outcome";
export const OUTCOME_RS = "omega_engine/crates_rs/omega_types/src/context_outcome.rs";
export const PILOT_SOURCES = {
  "evidence_manifest.json": "omega_engine/crates_rs/omega_contracts/evidence/observation_cost_pilot.evidence_manifest.json",
  "codex_pin.json": "omega_engine/crates_rs/omega_symbol_game/context/observation_cost.codex_pin.json",
  "obl04_record.json": "dag/derivations/03_finite_obstruction/der_340/evidence/anomalon/observation_cost_pilot.obl04_record.json",
};
export const RECORDER = {
  test: "omega_engine/crates_rs/tests/omega_symbol_game/context_offline_verify.rs::record_anomalon_web_pilot_fixtures",
  command:
    "cd omega_engine/crates_rs && ANOMALON_WEB_FIXTURE_DIR=$PWD/../../omega_engine_applications/anomalon_web/lib/context/fixtures/recorded cargo test -p omega_symbol_game --test context_offline_verify record_anomalon_web_pilot_fixtures -- --ignored",
  note: "a debug build attested beside the pilot manifest by the test rig, signed with the test-only/host-records key; HISTORICAL replay of the same binary",
};

// OUTCOME_MAP rows as the Rust const spells them: row(SOURCE_X, "label", "variant").
export function outcomeRows(rs) {
  const sources = Object.fromEntries([...rs.matchAll(/pub const (SOURCE_\w+): &str = "([^"]+)";/g)].map((m) => [m[1], m[2]]));
  const body = rs.slice(rs.indexOf("pub const OUTCOME_MAP"), rs.indexOf("];", rs.indexOf("pub const OUTCOME_MAP")));
  return [...body.matchAll(/row\(\s*(SOURCE_\w+),\s*"([^"]*)",\s*"([^"]*)",?\s*\)/g)].map((m) => ({ source: sources[m[1]], label: m[2], variant: m[3] }));
}

export function causeNames(rs) {
  const m = /pub const ALL: \[ResidualCause; \d+\] = \[([^\]]*)\]/.exec(rs);
  return m[1].split(",").map((s) => s.trim().replace(/^Self::/, "")).filter(Boolean)
    .map((c) => c.replace(/([a-z])([A-Z])/g, "$1_$2").toLowerCase());
}

// Public wording for the three residual causes (plan residual_by_cause.md).
export const CAUSE_LABELS = { compute: "not enough compute", no_known_answer: "no known answer", time: "took too long" };

function writeJson(p, v) {
  writeFileSync(p, `${JSON.stringify(v, null, 2)}\n`);
}

function main() {
  const solveDir = path.join(app, "lib/solve/fixtures");
  mkdirSync(solveDir, { recursive: true });
  const goldens = readdirSync(path.join(repo, GOLDENS)).filter((n) => n.endsWith(".json")).sort();
  const solveFiles = goldens.map((name) => {
    copyFileSync(path.join(repo, GOLDENS, name), path.join(solveDir, name));
    return { path: name, source: `${GOLDENS}/${name}`, sha256: sha(path.join(solveDir, name)) };
  });
  writeJson(path.join(solveDir, "manifest.json"), {
    schema: "anomalon_web.engine_fixtures.v1",
    authority_effect: "None",
    generator: "scripts/sync-engine-fixtures.mjs",
    files: solveFiles,
  });

  const rs = readFileSync(path.join(repo, OUTCOME_RS), "utf8");
  const causes = causeNames(rs);
  writeJson(path.join(app, "lib/solve/cause_map.json"), {
    schema: "anomalon_web.cause_map.v1",
    authority_effect: "None",
    source: OUTCOME_RS,
    causes: Object.fromEntries(causes.map((c) => [c, CAUSE_LABELS[c] ?? c])),
    outcome_map: outcomeRows(rs),
  });

  const ctxDir = path.join(app, "lib/context/fixtures");
  mkdirSync(path.join(ctxDir, "recorded"), { recursive: true });
  const copied = Object.entries(PILOT_SOURCES).map(([name, source]) => {
    copyFileSync(path.join(repo, source), path.join(ctxDir, name));
    return { path: name, source, sha256: sha(path.join(ctxDir, name)) };
  });
  const recorded = readdirSync(path.join(ctxDir, "recorded")).filter((n) => n.endsWith(".json")).sort()
    .map((name) => ({ path: `recorded/${name}`, source: "recorder", sha256: sha(path.join(ctxDir, "recorded", name)) }));
  writeJson(path.join(ctxDir, "manifest.json"), {
    schema: "anomalon_web.engine_fixtures.v1",
    authority_effect: "None",
    generator: "scripts/sync-engine-fixtures.mjs",
    recorder: RECORDER,
    files: [...copied, ...recorded],
  });
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
