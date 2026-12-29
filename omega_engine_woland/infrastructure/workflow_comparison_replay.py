"""Offline deterministic replay, anchored to caller-supplied receipt and fixture pins."""
from pathlib import Path
from copy import deepcopy
from .claim_hygiene_runtime import ClaimHygieneRuntime
from .workflow_comparison import FIXTURES, _bindings, _planned, _score, normalized_findings
from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes, digest_bytes
from omega_engine.moscow.operads.domain.anti_skills.json_wire import loads_strict_json


def replay_deterministic_report(directory: Path, *, repo_root: Path, expected_receipt_digest: str):
    report = loads_strict_json((directory / "report.json").read_text(encoding="utf8"))
    claimed = report.pop("receipt_digest", None)
    if claimed != expected_receipt_digest or digest_bytes(canonical_bytes(report)) != claimed:
        raise ValueError("COMPARISON_RECEIPT_MISMATCH")
    if report["request"]["profile"] != "deterministic" or report["status"] != "COMPLETED":
        raise ValueError("COMPARISON_NOT_REPLAYABLE")
    raw = (repo_root / FIXTURES).read_bytes()
    if raw != (directory / "fixtures.json").read_bytes() or digest_bytes(raw) != report["fixture_digest"]:
        raise ValueError("COMPARISON_FIXTURE_MISMATCH")
    if loads_strict_json((directory / "request.json").read_text(encoding="utf8")) != report["request"]:
        raise ValueError("COMPARISON_REQUEST_MISMATCH")
    cases = loads_strict_json(raw.decode("utf8"))["cases"][:report["request"]["max_cases"]]
    runtime = ClaimHygieneRuntime(repo_root)
    planned = _planned(runtime).candidates[0]
    if canonical_bytes(report["execution_bindings"])!=canonical_bytes({"deterministic":_bindings(runtime,planned)}):
        raise ValueError("COMPARISON_BINDINGS_MISMATCH")
    if len(report["cases"]) != len(cases) or report["syntax_digest"] != planned.syntax_digest:
        raise ValueError("COMPARISON_COVERAGE_MISMATCH")
    for case, row in zip(cases, report["cases"], strict=True):
        if any(row[k] != case[k] for k in ("case_id","category","expected")):
            raise ValueError("COMPARISON_CASE_MISMATCH")
        direct = runtime.direct(case["paper"],case["code"])
        composed = runtime.run(case["paper"],case["code"],workflow=planned.workflow)
        recorded = deepcopy(row["composed"])
        # A binary's local path is provenance; the exact binary digest is custody.
        for value in (recorded, composed):
            if value.get("native_binary"):
                value["native_binary"].pop("path",None)
        if canonical_bytes(row["direct"]) != canonical_bytes(direct) or canonical_bytes(recorded) != canonical_bytes(composed):
            raise ValueError("COMPARISON_REPLAY_MISMATCH")
        a,b = normalized_findings(direct), normalized_findings(composed["output"])
        if (row["direct_score"] != _score(a,case["expected"]) or row["composed_score"] != _score(b,case["expected"])
                or row["agreement"] != (a==b and direct["status"]==composed["output"]["status"])):
            raise ValueError("COMPARISON_SCORE_MISMATCH")
        if row["status"]!="COMPLETED":
            raise ValueError("COMPARISON_COVERAGE_MISMATCH")
    if (report["completed_pairs"]!=len(cases) or report["expected_cases"]!=len(cases)
            or report["agreements"]!=sum(row["agreement"] for row in report["cases"])
            or report["calls"] or report["calls_attempted"] or report["unattempted_cases"]):
        raise ValueError("COMPARISON_SUMMARY_MISMATCH")
    for route in ("direct","composed"):
        scores=[row[route+"_score"] for row in report["cases"]]
        tp,fp,fn=(sum(s[key] for s in scores) for key in ("true_positive","false_positive","false_negative"))
        expected={"scored_cases":len(cases),"unscored_cases":0,"true_positive":tp,"false_positive":fp,"false_negative":fn,
                  "precision":tp/(tp+fp) if tp+fp else (1.0 if not fn else None),
                  "recall":tp/(tp+fn) if tp+fn else 1.0}
        if report["routes"][route]!=expected:
            raise ValueError("COMPARISON_SUMMARY_MISMATCH")
    return {"status":"REPLAYED", "cases":len(cases), "authority_effect":"None", "admission":"Unadmitted"}
