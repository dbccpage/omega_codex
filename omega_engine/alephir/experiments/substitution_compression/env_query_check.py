"""Env-query re-derivation check for the pilot (trunk) slice.

AuthorityEffect: None. For each pilot module, the declarations are
re-derived through ExportIR's `--env-query` mode — a different code
path from the `.olean` scan that produced the corpus — in a separate
Lean process whose only inputs are the compiled `.olean` artifacts.
The re-derived records are compared field by field against the
records decoded from the candidate archive (`results/archive_pilot.json`),
not against `reference.jsonl`: comparing the reference with a
re-derivation of itself would pass with a corrupt archive
(ALEPHIR_REFACTOR_004). An archive that does not decode fails the
check. The decoded records are also compared with the reference and
reported as `decoded_vs_reference`. This is re-derivation from the
elaborated environment, not kernel replay, and it is not claimed as
such.

`source_file` is reported separately: in scan mode the exporter fills
it with the artifact path it was handed, in env-query mode with the
imported module context, so a difference there is an exporter-mode
artifact, not a record difference. Every other field must match
exactly.
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent

from aleph_ir.infrastructure.production_archive import canon_record, dumps  # noqa: E402
from . import subst  # noqa: E402

COMPARE_FIELDS = ("schema_version", "module", "name", "kind",
                  "level_params", "type_tree", "body_tree",
                  "type_binders", "body_binders", "deps_type",
                  "deps_body", "extra")


def _refuse(report, out, code, detail):
    """An archive that does not decode fails the check; nothing partial."""
    report.update(ok=False, decode_refusal=code, decode_detail=detail)
    out.write_text(dumps(report) + "\n", encoding="utf-8")
    print(dumps({"ok": False, "decode_refusal": code}))
    return 1


def main():
    lean = os.environ["LEAN_BIN"]
    olean_root = Path(os.environ["SUBST_SCRATCH"]) / "olean"
    repo = HERE.parents[3]
    fm_lean = repo / "fm" / "lean"
    exporter = fm_lean / "AlephIR" / "ExportIR.lean"
    corpus = HERE / "corpus"
    split = json.loads((corpus / "split_manifest.json").read_text())
    records = [canon_record(json.loads(line)) for line in
               (corpus / "reference.jsonl").read_text().splitlines()
               if line.strip()]
    reference_pilot = [r for r in records
                       if split["modules"][r["module"]]["split"] == "side"]
    report = {"schema": "aleph_ir.subst-envquery/v1",
              "authority_effect": "None", "modules": {},
              "compared_against": "decoded-candidate-archive",
              "records_compared": 0, "records_matched": 0,
              "field_mismatches": {}, "not_found": [],
              "source_file_differs": 0, "kernel_replay": False}
    out = HERE / "results" / "env_query_check.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    archive_path = HERE / "results" / "archive_pilot.json"
    try:
        archive = json.loads(archive_path.read_text(encoding="utf-8"))
        pilot = subst.decode_records(archive)
    except (OSError, ValueError) as exc:
        return _refuse(report, out, "archive-unreadable", str(exc)[:300])
    except subst.SubstRefusal as exc:
        return _refuse(report, out, exc.code, exc.detail)
    report["archive_sha256"] = hashlib.sha256(
        archive_path.read_bytes()).hexdigest()
    report["decoded_vs_reference"] = {
        k: v for k, v in subst.compare_records(reference_pilot, pilot).items()
        if k in ("ok", "count_reference", "count_decoded",
                 "field_mismatches", "reasons")}
    by_module = {}
    for record in pilot:
        by_module.setdefault(record["module"], []).append(record)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(olean_root)
    # ExportIR's env-query mode spawns `lean` as an external process;
    # the pinned toolchain bin directory must be on PATH for it.
    env["PATH"] = str(Path(lean).parent) + os.pathsep + env.get(
        "PATH", "")
    for module, rows in sorted(by_module.items()):
        cmd = [lean, "--run", str(exporter), "--env-query",
               "--include-proofs", "--module", module]
        for row in rows:
            cmd += ["--decl", row["name"]]
        proc = subprocess.run(cmd, cwd=str(fm_lean), env=env,
                              capture_output=True, timeout=1200)
        if proc.returncode != 0:
            report["modules"][module] = {
                "status": "env-query-failed",
                "error": proc.stderr.decode("utf-8", "replace")[:300]}
            continue
        derived = {}
        for line in proc.stdout.decode("utf-8").splitlines():
            if not line.strip():
                continue
            item = json.loads(line)
            derived[item["requested_name"]] = item
        matched = 0
        for row in rows:
            item = derived.get(row["name"])
            if not item or not item.get("found") or item.get("record") is None:
                report["not_found"].append(
                    {"module": module, "name": row["name"]})
                continue
            other = canon_record(item["record"])
            report["records_compared"] += 1
            fields = [f for f in COMPARE_FIELDS
                      if row.get(f) != other.get(f)]
            if row.get("source_file") != other.get("source_file"):
                report["source_file_differs"] += 1
            for field in fields:
                report["field_mismatches"][field] = \
                    report["field_mismatches"].get(field, 0) + 1
            if not fields:
                matched += 1
                report["records_matched"] += 1
        report["modules"][module] = {"status": "checked",
                                     "records": len(rows),
                                     "matched": matched}
    report["ok"] = (report["records_compared"] == len(pilot)
                    and report["records_matched"] == len(pilot)
                    and not report["not_found"]
                    and len(pilot) == len(reference_pilot)
                    and report["decoded_vs_reference"]["ok"])
    out.write_text(dumps(report) + "\n", encoding="utf-8")
    print(dumps({"ok": report["ok"], "compared": report["records_compared"],
                 "matched": report["records_matched"],
                 "pilot_records": len(pilot)}))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
