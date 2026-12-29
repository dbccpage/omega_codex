"""Versioned, zero-inference reevaluation of source-verified retained responses."""
from copy import deepcopy
from pathlib import Path
from omega_engine.moscow.operads.contracts.claim_hygiene_scoring_v2 import POLICY, normalize_audit_v2
from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes, digest_bytes
from omega_engine.moscow.operads.domain.anti_skills.json_wire import loads_strict_json
from .workflow_comparison import _score, _write
from .workflow_comparison_replay_v2 import replay_comparison_v2

DRIVERS = ("omega_engine/moscow/operads/contracts/claim_hygiene_scoring_v2.py",
           "omega_engine_woland/infrastructure/workflow_comparison_rescore.py")


def evaluate_retained_cases(parent):
    rows=[]
    for case in parent["cases"]:
        row={k:deepcopy(case[k]) for k in ("case_id","category","expected","call_ordinals")}
        row["status"]="INCOMPLETE"
        for route in ("direct","composed"):
            output=case["direct"] if route=="direct" else case["composed"].get("output")
            if output is None:
                row[route+"_failure"]="RETAINED_OUTPUT_UNAVAILABLE"
                continue
            try:
                normalized=normalize_audit_v2(output)
                row[route+"_normalization"]=normalized
                row[route+"_score"]=_score(normalized["identities"],case["expected"])
                row[route+"_disposition"]=output["status"]
            except (ValueError,TypeError) as error:
                row[route+"_failure"]=str(error)
        if all(route+"_score" in row for route in ("direct","composed")):
            row["status"]="COMPLETED"
            row["agreement"]=(row["direct_normalization"]["identities"]==row["composed_normalization"]["identities"]
                and row["direct_disposition"]==row["composed_disposition"])
        rows.append(row)
    routes={}
    for route in ("direct","composed"):
        scores=[r[route+"_score"] for r in rows if route+"_score" in r]
        tp,fp,fn=(sum(s[k] for s in scores) for k in ("true_positive","false_positive","false_negative"))
        routes[route]={"scored_cases":len(scores),"unscored_cases":len(rows)-len(scores),
            "true_positive":tp,"false_positive":fp,"false_negative":fn,
            "precision":tp/(tp+fp) if tp+fp else (1.0 if scores and not fn else None),
            "recall":tp/(tp+fn) if tp+fn else (1.0 if scores else None),
            "exact_cases":sum(s["exact"] for s in scores)}
    complete=sum(r["status"]=="COMPLETED" for r in rows)
    return {"cases":rows,"routes":routes,"completed_pairs":complete,
        "agreements":sum(r.get("agreement",False) for r in rows),
        "status":"COMPLETED" if complete==len(rows) else "INCOMPLETE"}


def rescore_workflow(*, input_directory, output_directory, repo_root, expected_receipt_digest):
    root=Path(repo_root).resolve()
    source=Path(input_directory).resolve()
    destination=Path(output_directory).resolve()
    if not source.is_relative_to(root) or destination==source or destination.is_relative_to(source):
        raise ValueError("RESCORE_PATH_INVALID")
    if destination.exists():
        raise ValueError("RESCORE_OUTPUT_EXISTS")
    raw=(source/"report.json").read_bytes()
    parent=loads_strict_json(raw.decode("utf8"))
    if parent.get("schema_version")!="oeop.workflow-comparison.v4":
        raise ValueError("RESCORE_SOURCE_VERSION_UNSUPPORTED")
    replay=replay_comparison_v2(source,repo_root=root,expected_receipt_digest=expected_receipt_digest)
    if (source/"report.json").read_bytes()!=raw:
        raise ValueError("RESCORE_SOURCE_CHANGED")
    report={"schema_version":"oeop.workflow-comparison-rescore.v1","authority_effect":"None","admission":"Unadmitted",
        "scoring_policy":POLICY,"source_report":(source/"report.json").relative_to(root).as_posix(),
        "source_receipt_digest":expected_receipt_digest,"source_report_sha256":digest_bytes(raw),
        "source_replay":replay,"source_bindings":parent["model_configuration"],
        "execution_bindings":parent["execution_bindings"],"fixture_digest":parent["fixture_digest"],
        "scorer_sources":{p:digest_bytes((root/p).read_bytes()) for p in DRIVERS},
        "model_inference_repeated":False,"new_attempts":0,"new_cost_microusd":0,"reused_calls":len(parent["calls"]),
        "aggregate_budget":parent["aggregate_budget"],
        "source_cost_observation":parent["cost_observation"],
        "retained_case_failures":{c["case_id"]:c.get("code") for c in parent["cases"] if c["status"]!="COMPLETED"},
        **evaluate_retained_cases(parent)}
    report["receipt_digest"]=digest_bytes(canonical_bytes(report))
    destination.mkdir(parents=True,exist_ok=False)
    _write(destination/"report.json",report)
    return report


def verify_rescore(directory, *, repo_root, expected_receipt_digest):
    root=Path(repo_root).resolve()
    report=loads_strict_json((Path(directory)/"report.json").read_text(encoding="utf8"))
    digest=report.pop("receipt_digest",None)
    if digest!=expected_receipt_digest or digest_bytes(canonical_bytes(report))!=digest:
        raise ValueError("RESCORE_RECEIPT_MISMATCH")
    source=(root/report["source_report"]).resolve()
    if not source.is_relative_to(root) or digest_bytes(source.read_bytes())!=report["source_report_sha256"]:
        raise ValueError("RESCORE_SOURCE_MISMATCH")
    parent=loads_strict_json(source.read_text(encoding="utf8"))
    claimed=parent.pop("receipt_digest",None)
    if claimed!=report["source_receipt_digest"] or digest_bytes(canonical_bytes(parent))!=claimed:
        raise ValueError("RESCORE_SOURCE_MISMATCH")
    if report["scorer_sources"]!={p:digest_bytes((root/p).read_bytes()) for p in DRIVERS} or report["scoring_policy"]!=POLICY:
        raise ValueError("RESCORE_SCORER_MISMATCH")
    for key,value in evaluate_retained_cases(parent).items():
        if report[key]!=value:
            raise ValueError("RESCORE_EVALUATION_MISMATCH")
    if (report["aggregate_budget"]!=parent["aggregate_budget"] or report["new_attempts"]!=0 or
            report["new_cost_microusd"]!=0 or report["model_inference_repeated"] is not False or
            report["reused_calls"]!=len(parent["calls"])):
        raise ValueError("RESCORE_BUDGET_MISMATCH")
    if (report["schema_version"]!="oeop.workflow-comparison-rescore.v1" or
            report["authority_effect"]!="None" or report["admission"]!="Unadmitted" or
            report["source_bindings"]!=parent["model_configuration"] or
            report["execution_bindings"]!=parent["execution_bindings"] or
            report["fixture_digest"]!=parent["fixture_digest"] or
            report["source_cost_observation"]!=parent["cost_observation"]):
        raise ValueError("RESCORE_BINDING_MISMATCH")
    replay=replay_comparison_v2(source.parent,repo_root=root,expected_receipt_digest=claimed)
    if replay!=report["source_replay"]:
        raise ValueError("RESCORE_PARENT_REPLAY_MISMATCH")
    return {"status":"REPLAYED","cases":len(report["cases"]),"completed_pairs":report["completed_pairs"],
        "agreements":report["agreements"],"new_attempts":0,"new_cost_microusd":0,"model_inference_repeated":False}
