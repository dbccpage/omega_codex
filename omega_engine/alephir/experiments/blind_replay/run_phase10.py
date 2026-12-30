"""ALEPHIR_REFACTOR_010: blind replay of every held-out archive entry.

AuthorityEffect: None.

For the frozen Aleph split of ALEPHIR_REFACTOR_009:
  1. export train/held-out modules (default records, as Phase 09) and mine the
     schema archive with `aleph-ir mine-schemas`;
  2. decode the held-out archive with `aleph-ir archive-statements`;
  3. for each held-out module M: export full records (`--include-internal
     --include-proofs --structured-names`), write the oracle from M's own
     `.olean`, stage the oleans of M's imports (never M) in a fresh directory,
     and run `aleph-blind-replay replay --statement-from` for every archive
     entry of M, with the oracle;
  4. also replay every full record of M from the records (statement and
     archive-proof modes).
Writes `report.json` in WORKDIR.  Needs Lean 4.35 on PATH, the frozen-split
modules and `aleph-export-ir` / `aleph-blind-replay` built in fm/lean, and
`cargo build --release` in src/alephir.

Usage: python3 -I run_phase10.py WORKDIR
"""
from __future__ import annotations

import collections
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[4]
LEAN = REPO / "fm" / "lean"
LIB = LEAN / ".lake" / "build" / "lib" / "lean"
EXPORT = LEAN / ".lake" / "build" / "bin" / "aleph-export-ir"
REPLAY = LEAN / ".lake" / "build" / "bin" / "aleph-blind-replay"
ALEPH_IR = REPO / "src" / "alephir" / "target" / "release" / "aleph-ir"
SPLIT = REPO / "omega_engine/alephir/experiments/substitution_compression/corpus/split_manifest.json"


def module_parts(mod: str) -> list[str]:
    parts, cur, guarded = [], "", False
    for ch in mod:
        if ch == "«":
            guarded = True
        elif ch == "»":
            guarded = False
        elif ch == "." and not guarded:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    parts.append(cur)
    return parts


def olean_of(mod: str) -> Path:
    # not `with_suffix`: module components contain dots (`0.0.1.1.0.Mark`)
    return Path(str(LIB.joinpath(*module_parts(mod))) + ".olean")


def run(args: list[str], out: Path | None = None) -> subprocess.CompletedProcess:
    p = subprocess.run([str(a) for a in args], capture_output=True, text=True)
    if out is not None:
        out.write_text(p.stdout)
    return p


def export(mod: str, dest: Path, full: bool) -> dict:
    flags = ["--include-internal", "--include-proofs", "--structured-names"] if full else []
    p = run([EXPORT, "--pairs", mod, olean_of(mod), *flags])
    recs, receipt = [], None
    for line in p.stdout.splitlines():
        if json.loads(line).get("schema") == "export-ir-v2":
            recs.append(line)
    for line in p.stderr.splitlines():
        try:
            j = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(j, dict) and j.get("kind") == "export_receipt":
            receipt = j
    dest.write_text("\n".join(recs) + "\n")
    if receipt is None or receipt.get("process_outcome") != "emitted":
        raise SystemExit(f"export failed for {mod}: {p.stderr[:400]}")
    return receipt


def stage(receipt: dict, target: str, dest: Path) -> None:
    """Copy the oleans of every loaded non-Init module except the target."""
    if dest.exists():
        shutil.rmtree(dest)
    for mod in receipt["provenance"]["loaded_modules"]:
        if mod == target or mod == "Init" or mod.startswith("Init.") or mod.startswith("Lean.") or mod.startswith("Std."):
            continue
        src = olean_of(mod)
        rel = src.relative_to(LIB)
        for ext in ("", ".private", ".server"):
            s = Path(str(src) + ext)
            if s.exists():
                d = dest / rel.parent / s.name
                d.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(s, d)
    assert not Path(str(dest.joinpath(*module_parts(target))) + ".olean").exists()


def replay_args(records: Path, imports: list[str], spath: Path, proof: str, oracle: Path,
                statement_from: Path | None) -> list:
    args = [REPLAY, "replay", "--records", records, "--proof", proof, "--oracle", oracle,
            "--search-path", spath]
    for i in imports:
        args += ["--import", i]
    if statement_from is not None:
        args += ["--statement-from", statement_from]
    return args


def replay(records: Path, target: str, imports: list[str], spath: Path, proof: str,
           oracle: Path, statement_from: Path | None = None) -> dict:
    p = run(replay_args(records, imports, spath, proof, oracle, statement_from) + ["--target", target])
    try:
        return json.loads(p.stdout)
    except json.JSONDecodeError:
        return {"verdict": "crash", "detail": p.stderr[:300]}


def replay_batch(records: Path, targets: list[str], imports: list[str], spath: Path, proof: str,
                 oracle: Path, statement_from: Path | None, scratch: Path) -> list[dict]:
    """One process for many targets (`--targets-file`): records are parsed and
    modules imported once.  If the batch dies part way, the rest run one by one."""
    tf = scratch / "targets.txt"
    tf.write_text("".join(t + "\n" for t in targets))
    p = run(replay_args(records, imports, spath, proof, oracle, statement_from) + ["--targets-file", tf])
    out = []
    for line in p.stdout.splitlines():
        try:
            out.append(json.loads(line))
        except json.JSONDecodeError:
            break
    for j, t in zip(out, targets):
        if j.get("target") not in (None, t):
            raise SystemExit(f"batch receipt order broken: {j.get('target')} != {t}")
    return out + [replay(records, t, imports, spath, proof, oracle, statement_from) for t in targets[len(out):]]


VERIFIED = ("blind-replay-verified", "blind-statement-verified")


def key(j: dict) -> str:
    return j["verdict"] if j["verdict"] != "refused" else "refused:" + j.get("refusal", "?")


def main() -> int:
    w = Path(sys.argv[1]).resolve()
    w.mkdir(parents=True, exist_ok=True)
    manifest = json.loads(SPLIT.read_text())
    mods = {s: [k for k, v in manifest["modules"].items() if v["split"] == s and v["status"] == "exported"]
            for s in ("train", "heldout")}
    args = []
    for split in ("train", "heldout"):
        (w / split).mkdir(exist_ok=True)
        for m in mods[split]:
            f = w / split / (module_parts(m)[-1] + ".jsonl")
            export(m, f, full=False)
            args += [f"--{split}", f]
    rules = REPO / "src/alephir/tests/fixtures/phase09/rules.records.jsonl"
    mine = run([ALEPH_IR, "mine-schemas", *args, "--rules", rules, "--out", w / "mine", "--limit", "5"])
    mine_j = json.loads(mine.stdout)
    written = mine_j["payload"]["archives_written"]
    held = [p for p in written if "heldout" in Path(p).name and Path(p).suffix != ".json" and "schema" in Path(p).name]
    if len(held) != 1:
        raise SystemExit(f"cannot pick the held-out schema archive from {written}")
    stmts = w / "heldout_statements.jsonl"
    dec = json.loads(run([ALEPH_IR, "archive-statements", "--archive", held[0], "--out", stmts]).stdout)
    entries = [json.loads(l) for l in stmts.read_text().splitlines() if l.strip()]
    report = {"schema": "aleph_ir.phase10-blind-replay-report/v1", "archive": held[0],
              "archive_entries": len(entries), "decode": dec.get("outcome"), "modules": {}}
    totals = collections.Counter()
    for m in mods["heldout"]:
        base = module_parts(m)[-1]
        full = w / "full" / (base + ".jsonl")
        full.parent.mkdir(exist_ok=True)
        receipt = export(m, full, full=True)
        oracle = w / "full" / (base + ".oracle.json")
        osum = json.loads(run([REPLAY, "oracle", "--module", m, "--olean", olean_of(m), "--records", full,
                               "--out", oracle]).stdout)
        imports = sorted(set(json.loads(oracle.read_text())["module_imports"]))
        spath = w / "stage" / base
        stage(receipt, m, spath)
        names = {json.loads(l)["name"] for l in full.read_text().splitlines() if l.strip()}
        default_names = {json.loads(l)["name"] for l in (w / "heldout" / (base + ".jsonl")).read_text().splitlines() if l.strip()}
        mine_entries = [e for e in entries if isinstance(e["name"], str) and e["name"] in default_names]
        per = {"oracle": {k: osum[k] for k in ("records", "type_exact", "body_checked", "body_exact",
                                               "types_in_absorbed_fragment", "refusals")},
               "oracle_mismatches": len(osum["mismatches"]), "imports": imports,
               "archive_entries": len(mine_entries)}
        for label, items in (("archive_statement", [(e["name"], "statement", stmts) for e in mine_entries]),
                             ("archive_statement_archive_proof", [(e["name"], "archive", stmts) for e in mine_entries]),
                             ("record_statement", [(n, "statement", None) for n in sorted(names)]),
                             ("record_archive_proof", [(n, "archive", None) for n in sorted(names)])):
            c, ex = collections.Counter(), {}
            if not items:
                results = []
            else:
                _, proof, sf = items[0]
                assert all(i[1:] == (proof, sf) for i in items)
                results = replay_batch(full, [n for n, _, _ in items], imports, spath, proof, oracle, sf,
                                       w / "full")
            for (n, _, _), j in zip(items, results):
                k = key(j)
                c[k] += 1
                if k not in VERIFIED:
                    ex.setdefault(k, [n, str(j.get("detail") or j.get("oracle_mismatches"))[:200]])
            per[label] = {"counts": dict(c), "examples": ex}
            totals[label + ":" + "verified"] += sum(c[v] for v in VERIFIED)
            totals[label + ":" + "total"] += len(items)
        report["modules"][m] = per
        print(m, json.dumps({k: v["counts"] for k, v in per.items() if isinstance(v, dict) and "counts" in v}), flush=True)
    report["totals"] = dict(totals)
    report["archive_entries_matched_to_modules"] = sum(v["archive_entries"] for v in report["modules"].values())
    (w / "report.json").write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")
    print(json.dumps(report["totals"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
