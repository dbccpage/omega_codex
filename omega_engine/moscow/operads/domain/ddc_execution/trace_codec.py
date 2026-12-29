"""Pure, bounded validation of trace snapshots and journal transitions.

Private validators raise only TraceError. Public decoders return canonical Results.
Snapshots retain their exact bytes, including adopted report formatting.
"""

import base64
import binascii
import hashlib
import json
import math
import re
import uuid
from dataclasses import asdict

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .artifact_output import ArtifactOutput
from .constants import ADMITTED_FINITE_COLOURS, EVIDENCE_TRACE_SCHEMA, REQUIRED_CONTRACTIVE_RUNS
from .evaluator_descriptor import EvaluatorDescriptor
from .evidence_trace_report import EvidenceTraceReport
from .execution_run_record import ExecutionRunRecord
from .trace_contract import (
    CONTROL_GROWTH,
    CONTROL_LIMIT,
    CONTROL_SCHEMA,
    JOURNAL_LIMIT,
    REFUSAL_LIMIT,
    REPORT_LIMIT,
    REQUEST_LIMIT,
    ROW_LIMIT,
    TRANSACTION_DOMAIN,
)
from .trace_error import TraceError


def canonical_bytes(value: object) -> bytes:
    try:
        return json.dumps(
            value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
        ).encode("utf-8")
    except (UnicodeError, ValueError, RecursionError) as exc:
        raise TraceError(
            "TRACE_INVALID", "Value has no bounded canonical UTF-8 JSON encoding"
        ) from exc


def digest(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def _check(condition: bool, message: str, code: str = "TRACE_INVALID") -> None:
    if not condition:
        raise TraceError(code, message)


def _keys(value: object, names: set[str], label: str) -> dict:
    _check(type(value) is dict and set(value) == names, f"Invalid {label} fields")
    return value


def _text(value: object, label: str, maximum: int = 4096, empty: bool = False) -> str:
    _check(type(value) is str, f"{label} must be text")
    try:
        size = len(value.encode("utf-8"))
    except UnicodeError as exc:
        raise TraceError("TRACE_INVALID", f"Invalid UTF-8 {label}") from exc
    _check((empty or bool(value.strip())) and size <= maximum, f"Invalid {label} size")
    return value


def _uuid(value: object) -> str:
    _text(value, "UUID", 36)
    try:
        parsed = uuid.UUID(value)
    except ValueError as exc:
        raise TraceError("TRACE_INVALID", "Invalid UUID") from exc
    _check(str(parsed) == value, "UUID must have canonical lowercase spelling")
    return value


def _skill(value: object) -> str:
    _text(value, "skill_id", 128)
    _check(re.fullmatch(r"[a-z0-9][a-z0-9_-]*", value) is not None, "Invalid skill identifier")
    return value


def _digest(value: object) -> str:
    _check(
        type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None,
        "Invalid SHA-256 digest",
    )
    return value


def _signature(value: object) -> str:
    _text(value, "signature", 1024)
    match = re.fullmatch(r"\(([^()]*)\) -> ([A-Za-z]+)", value)
    _check(match is not None, "Invalid colour signature")
    sources = match[1].split(", ") if match[1] else []
    _check(
        len(sources) <= 64
        and all(colour in ADMITTED_FINITE_COLOURS for colour in sources)
        and match[2] in ADMITTED_FINITE_COLOURS,
        "Unknown signature colour",
    )
    return value


def _pairs(items: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in items:
        _check(key not in result, "Duplicate JSON object key")
        result[key] = value
    return result


def _invalid_number(value: str) -> None:
    raise TraceError("TRACE_INVALID", f"Non-finite JSON number: {value}")


def _finite(value: object) -> bool:
    if type(value) not in (int, float):
        return False
    try:
        return math.isfinite(value)
    except OverflowError:
        return False


def _json(raw: bytes, limit: int) -> object:
    _check(
        type(raw) is bytes and len(raw) <= limit,
        "Snapshot exceeds its byte limit",
        "TRACE_CAPACITY",
    )
    _check(not raw.startswith(b"\xef\xbb\xbf"), "UTF-8 BOM is forbidden")
    try:
        return json.loads(
            raw.decode("utf-8"), object_pairs_hook=_pairs, parse_constant=_invalid_number
        )
    except (ValueError, UnicodeError, RecursionError) as exc:
        raise TraceError("TRACE_INVALID", "Malformed bounded UTF-8 JSON") from exc


def _row(value: object, skill_id: str, signature: str) -> dict:
    row = _keys(
        value,
        {
            "timestamp",
            "skill_name",
            "source_colours",
            "target_colour",
            "inputs",
            "output",
            "residual_before",
            "residual_after",
            "residual_delta",
            "contractive",
            "findings_count",
        },
        "run",
    )
    _text(row["timestamp"], "timestamp", 128)
    _check(row["skill_name"] == skill_id, "Run belongs to another skill")
    sources = row["source_colours"]
    _check(
        type(sources) is list
        and len(sources) <= 64
        and all(type(c) is str and c in ADMITTED_FINITE_COLOURS for c in sources),
        "Invalid source colours",
    )
    _check(
        type(row["target_colour"]) is str and row["target_colour"] in ADMITTED_FINITE_COLOURS,
        "Invalid target colour",
    )
    _check(
        f"({', '.join(sources)}) -> {row['target_colour']}" == signature,
        "Run signature differs from trace",
    )
    _check(
        type(row["inputs"]) is list and len(row["inputs"]) == len(sources), "Invalid input arity"
    )
    for item in row["inputs"]:
        _text(item, "input", 4096, empty=True)
    output = _keys(row["output"], {"path", "sha256"}, "output")
    _text(output["path"], "output path")
    _check(
        type(output["sha256"]) is str
        and re.fullmatch(r"[0-9a-f]{64}", output["sha256"]) is not None,
        "Invalid report output digest",
    )
    before, after, delta = (row[k] for k in ("residual_before", "residual_after", "residual_delta"))
    _check(all(_finite(n) for n in (before, after, delta)), "Non-finite residual")
    _check(before >= 0 and after >= 0 and delta == after - before, "Inconsistent residual")
    count = row["findings_count"]
    _check(type(count) is int and count >= 0, "Invalid findings count")
    _check(
        type(row["contractive"]) is bool and row["contractive"] == (after < before and count == 0),
        "Inconsistent contraction marker",
    )
    return row


def _report(raw: bytes, skill_id: str | None = None, signature: str | None = None) -> dict:
    data = _keys(
        _json(raw, REPORT_LIMIT),
        {
            "schema",
            "skill_name",
            "signature",
            "total_runs",
            "contractive_runs",
            "required_contractive_runs",
            "residual_evidence_bar_satisfied",
            "authority_effect",
            "runs",
        },
        "report",
    )
    _skill(data["skill_name"])
    _signature(data["signature"])
    _check(
        data["schema"] == EVIDENCE_TRACE_SCHEMA and data["authority_effect"] == "None",
        "Report schema or authority mismatch",
    )
    _check(skill_id is None or data["skill_name"] == skill_id, "Report skill mismatch")
    _check(signature is None or data["signature"] == signature, "Report signature mismatch")
    _check(type(data["runs"]) is list, "Runs must be an array")
    for row in data["runs"]:
        _row(row, data["skill_name"], data["signature"])
    count = sum(row["contractive"] for row in data["runs"])
    expected = {
        "total_runs": len(data["runs"]),
        "contractive_runs": count,
        "required_contractive_runs": REQUIRED_CONTRACTIVE_RUNS,
    }
    _check(
        all(type(data[k]) is int and data[k] == v for k, v in expected.items()),
        "Report aggregates differ from rows",
    )
    _check(
        type(data["residual_evidence_bar_satisfied"]) is bool
        and data["residual_evidence_bar_satisfied"] == (count >= REQUIRED_CONTRACTIVE_RUNS),
        "Invalid evidence aggregate",
    )
    return data


def report_dict(skill_id: str, signature: str, rows: list[dict]) -> dict:
    count = sum(row["contractive"] for row in rows)
    return {
        "schema": EVIDENCE_TRACE_SCHEMA,
        "skill_name": skill_id,
        "signature": signature,
        "total_runs": len(rows),
        "contractive_runs": count,
        "required_contractive_runs": REQUIRED_CONTRACTIVE_RUNS,
        "residual_evidence_bar_satisfied": count >= REQUIRED_CONTRACTIVE_RUNS,
        "authority_effect": "None",
        "runs": rows,
    }


def run_record(row: dict) -> ExecutionRunRecord:
    return ExecutionRunRecord(
        row["timestamp"],
        row["skill_name"],
        tuple(row["source_colours"]),
        row["target_colour"],
        tuple(row["inputs"]),
        ArtifactOutput(**row["output"]),
        row["residual_before"],
        row["residual_after"],
        row["residual_delta"],
        row["contractive"],
        row["findings_count"],
    )


def report_value(data: dict) -> EvidenceTraceReport:
    return EvidenceTraceReport(
        data["schema"],
        data["skill_name"],
        data["signature"],
        data["total_runs"],
        data["contractive_runs"],
        data["required_contractive_runs"],
        data["residual_evidence_bar_satisfied"],
        "None",
        tuple(run_record(row) for row in data["runs"]),
    )


def decode_report(raw: bytes) -> Result[EvidenceTraceReport, TraceError]:
    try:
        return Ok(report_value(_report(raw)))
    except TraceError as exc:
        return Err(exc)


def _request(value: object) -> dict:
    request = _keys(
        value,
        {
            "trace_id",
            "operation_id",
            "skill_id",
            "agent_id",
            "signature",
            "evaluator",
            "inputs",
            "output_hint",
            "expected_report_digest",
        },
        "request",
    )
    _uuid(request["trace_id"])
    _uuid(request["operation_id"])
    _skill(request["skill_id"])
    _text(request["agent_id"], "agent", 256)
    _signature(request["signature"])
    descriptor = _keys(
        request["evaluator"],
        {
            "implementation_digest",
            "configuration_digest",
            "source_digest",
            "input_kind",
            "history_mode",
            "max_input_bytes",
            "max_run_bytes",
            "max_output_path_bytes",
        },
        "evaluator",
    )
    validation = EvaluatorDescriptor(**descriptor).validate()
    if isinstance(validation, Err):
        raise validation.error
    _check(
        type(request["inputs"]) is list and len(request["inputs"]) <= 64, "Invalid request inputs"
    )
    total = 0
    for item in request["inputs"]:
        _keys(item, {"label", "digest", "byte_length"}, "input snapshot")
        _text(item["label"], "input label", 4096, empty=True)
        _digest(item["digest"])
        _check(
            type(item["byte_length"]) is int
            and 0 <= item["byte_length"] <= descriptor["max_input_bytes"],
            "Invalid input byte length",
        )
        total += item["byte_length"]
    arity = (
        len(request["signature"].split(") -> ")[0][1:].split(", "))
        if not request["signature"].startswith("()")
        else 0
    )
    _check(len(request["inputs"]) == arity, "Request inputs differ from signature arity")
    _check(total <= descriptor["max_input_bytes"], "Input snapshots exceed evaluator budget")
    if request["output_hint"] is not None:
        _text(request["output_hint"], "output hint", descriptor["max_output_path_bytes"])
    if descriptor["history_mode"] == "pinned":
        _digest(request["expected_report_digest"])
    else:
        _check(
            request["expected_report_digest"] is None,
            "Independent evaluator cannot claim a pinned history",
        )
    _check(
        len(canonical_bytes(request)) <= REQUEST_LIMIT, "Request exceeds capacity", "TRACE_CAPACITY"
    )
    return request


def bounded_refusal(error: object) -> dict:
    code = str(getattr(error, "code", "MORPHISM_EVALUATION_REFUSED"))
    message = str(getattr(error, "detail", getattr(error, "message", str(error))))
    raw = (message or "Evaluator refused").encode("utf-8", errors="replace")
    if not re.fullmatch(r"[A-Za-z0-9_.:-]{1,128}", code):
        code = "MORPHISM_EVALUATION_REFUSED"
    refusal = {
        "code": code,
        "message": raw[:2048].decode("utf-8", errors="ignore") or "Evaluator refused",
        "message_digest": digest(raw),
        "truncated": len(raw) > 2048,
    }
    if len(canonical_bytes(refusal)) > REFUSAL_LIMIT:
        prefix = refusal["message"]
        refusal["truncated"] = True
        lower, upper = 0, len(prefix) - 1
        while lower < upper:
            middle = (lower + upper + 1) // 2
            refusal["message"] = prefix[:middle]
            if len(canonical_bytes(refusal)) <= REFUSAL_LIMIT:
                lower = middle
            else:
                upper = middle - 1
        refusal["message"] = prefix[:lower]
    return refusal


def _refusal(value: object) -> dict:
    value = _keys(value, {"code", "message", "message_digest", "truncated"}, "refusal")
    _text(value["code"], "refusal code", 128)
    _text(value["message"], "refusal message", 2048, empty=True)
    _check(bool(value["message"]), "Refusal message must not be empty")
    _digest(value["message_digest"])
    _check(type(value["truncated"]) is bool, "Invalid refusal truncation marker")
    if not value["truncated"]:
        _check(
            digest(value["message"].encode("utf-8")) == value["message_digest"],
            "Refusal digest mismatch",
        )
    _check(len(canonical_bytes(value)) <= REFUSAL_LIMIT, "Refusal exceeds capacity")
    return value


def legacy_operation_id(trace_id: str, index: int, row: dict) -> str:
    return str(uuid.uuid5(uuid.UUID(trace_id), f"legacy:{index}:{digest(canonical_bytes(row))}"))


def operation_entry(
    request: dict | None,
    request_digest: str,
    state: str,
    *,
    grant_digest: str | None = None,
    run_index: int | None = None,
    run_digest: str | None = None,
    result_report_digest: str | None = None,
    refusal: dict | None = None,
) -> dict:
    return {
        "request": request,
        "request_digest": request_digest,
        "state": state,
        "grant_digest": grant_digest,
        "run_index": run_index,
        "run_digest": run_digest,
        "result_report_digest": result_report_digest,
        "refusal": refusal,
        "row_budget": request["evaluator"]["max_run_bytes"] if request else 0,
        "control_budget": CONTROL_GROWTH if request else 0,
    }


def _control(raw: bytes) -> dict:
    control = _keys(
        _json(raw, CONTROL_LIMIT),
        {
            "schema",
            "trace_id",
            "skill_id",
            "signature",
            "source_digest",
            "state",
            "report_digest",
            "operations",
        },
        "control",
    )
    _check(canonical_bytes(control) == raw, "Control must be canonical JSON")
    _check(
        control["schema"] == CONTROL_SCHEMA and control["state"] in ("NEW", "INITIALIZED"),
        "Invalid control schema/state",
    )
    _uuid(control["trace_id"])
    _skill(control["skill_id"])
    _signature(control["signature"])
    _digest(control["source_digest"])
    _check(type(control["operations"]) is dict, "Invalid operation table")
    if control["state"] == "NEW":
        _check(
            control["report_digest"] is None and not control["operations"],
            "NEW control contains history",
        )
    else:
        _digest(control["report_digest"])
    names = {
        "request",
        "request_digest",
        "state",
        "grant_digest",
        "run_index",
        "run_digest",
        "result_report_digest",
        "refusal",
        "row_budget",
        "control_budget",
    }
    for op_id, entry in control["operations"].items():
        _uuid(op_id)
        _keys(entry, names, "operation metadata")
        _digest(entry["request_digest"])
        state = entry["state"]
        _check(state in ("RESERVED", "COMMITTED", "REFUSED", "LEGACY"), "Invalid operation state")
        if state != "LEGACY":
            request = _request(entry["request"])
            _check(
                digest(canonical_bytes(request)) == entry["request_digest"],
                "Request digest mismatch",
            )
            _check(
                request["operation_id"] == op_id
                and all(request[k] == control[k] for k in ("trace_id", "skill_id", "signature")),
                "Request identity mismatch",
            )
            _check(
                request["evaluator"]["source_digest"] == control["source_digest"],
                "Source binding mismatch",
            )
            _digest(entry["grant_digest"])
            _check(
                type(entry["row_budget"]) is int
                and entry["row_budget"] == request["evaluator"]["max_run_bytes"]
                and type(entry["control_budget"]) is int
                and entry["control_budget"] == CONTROL_GROWTH,
                "Reservation capacity mismatch",
            )
        else:
            _check(
                entry["request"] is None
                and entry["grant_digest"] is None
                and type(entry["row_budget"]) is int
                and entry["row_budget"] == 0
                and type(entry["control_budget"]) is int
                and entry["control_budget"] == 0,
                "Invalid legacy metadata",
            )
        if state in ("COMMITTED", "LEGACY"):
            _check(
                type(entry["run_index"]) is int
                and entry["run_index"] >= 0
                and entry["refusal"] is None,
                "Invalid committed metadata",
            )
            _digest(entry["run_digest"])
            _digest(entry["result_report_digest"])
        else:
            _check(
                all(entry[k] is None for k in ("run_index", "run_digest", "result_report_digest")),
                "Uncommitted operation references a run",
            )
            if state == "REFUSED":
                _refusal(entry["refusal"])
            else:
                _check(entry["refusal"] is None, "Reserved operation contains terminal refusal")
    return control


def _control_report(control: dict, report_raw: bytes | None) -> dict | None:
    if control["state"] == "NEW":
        _check(report_raw is None, "NEW control cannot accompany a report")
        return None
    _check(
        report_raw is not None and digest(report_raw) == control["report_digest"],
        "Report/control digest mismatch",
    )
    report = _report(report_raw, control["skill_id"], control["signature"])
    seen = set()
    for op_id, entry in control["operations"].items():
        if entry["state"] not in ("COMMITTED", "LEGACY"):
            continue
        index = entry["run_index"]
        _check(
            index < len(report["runs"]) and index not in seen,
            "Duplicate or out-of-range run mapping",
        )
        seen.add(index)
        row = report["runs"][index]
        _check(entry["run_digest"] == digest(canonical_bytes(row)), "Run digest mismatch")
        if entry["state"] == "LEGACY":
            _check(
                op_id == legacy_operation_id(control["trace_id"], index, row),
                "Legacy operation ID mismatch",
            )
            _check(
                entry["request_digest"] == digest(canonical_bytes({"legacy_operation_id": op_id})),
                "Legacy request digest mismatch",
            )
        else:
            request = entry["request"]
            _check(
                row["inputs"] == [item["label"] for item in request["inputs"]],
                "Run does not bind reserved inputs",
            )
            prefix = report_dict(
                control["skill_id"], control["signature"], report["runs"][: index + 1]
            )
            _check(
                digest(canonical_bytes(prefix)) == entry["result_report_digest"],
                "Committed result digest mismatch",
            )
    _check(seen == set(range(len(report["runs"]))), "History has unindexed rows")
    return report


def capacity_available(report_raw: bytes, control: dict) -> bool:
    reserved = [entry for entry in control["operations"].values() if entry["state"] == "RESERVED"]
    report_size = len(report_raw) + sum(entry["row_budget"] + 512 for entry in reserved)
    control_size = len(canonical_bytes(control)) + sum(
        entry["control_budget"] for entry in reserved
    )
    # Two byte snapshots of report and control, base64 expansion, plus envelope.
    journal_size = 4 * ((2 * report_size + 2 * control_size + 2) // 3) + 32768
    return (
        report_size <= REPORT_LIMIT
        and control_size <= CONTROL_LIMIT
        and journal_size <= JOURNAL_LIMIT
    )


def snapshot(raw: bytes | None) -> dict | None:
    return (
        None
        if raw is None
        else {"bytes": base64.b64encode(raw).decode("ascii"), "sha256": digest(raw)}
    )


def _snapshot(value: object, maximum: int, optional: bool = False) -> bytes | None:
    if value is None and optional:
        return None
    value = _keys(value, {"bytes", "sha256"}, "snapshot")
    _digest(value["sha256"])
    _check(
        type(value["bytes"]) is str and len(value["bytes"]) <= 4 * ((maximum + 2) // 3),
        "Encoded snapshot exceeds capacity",
    )
    try:
        raw = base64.b64decode(value["bytes"], validate=True)
    except (ValueError, binascii.Error) as exc:
        raise TraceError("TRACE_INVALID", "Invalid base64 snapshot") from exc
    _check(
        len(raw) <= maximum
        and base64.b64encode(raw).decode("ascii") == value["bytes"]
        and digest(raw) == value["sha256"],
        "Snapshot bytes/digest mismatch",
    )
    return raw


def journal_bytes(
    kind: str,
    previous_report: bytes | None,
    proposed_report: bytes,
    previous_control: bytes | None,
    proposed_control: bytes,
    operation_id: str | None = None,
    request_digest: str | None = None,
) -> bytes:
    control = _control(proposed_control)
    body = {
        "schema": 1,
        "kind": kind,
        "trace_id": control["trace_id"],
        "skill_id": control["skill_id"],
        "signature": control["signature"],
        "operation_id": operation_id,
        "request_digest": request_digest,
        "previous_report": snapshot(previous_report),
        "proposed_report": snapshot(proposed_report),
        "previous_control": snapshot(previous_control),
        "proposed_control": snapshot(proposed_control),
    }
    body["transaction_digest"] = digest(TRANSACTION_DOMAIN + canonical_bytes(body))
    return canonical_bytes(body)


def _journal(raw: bytes) -> tuple[dict, bytes | None, bytes, bytes | None, bytes]:
    body = _keys(
        _json(raw, JOURNAL_LIMIT),
        {
            "schema",
            "kind",
            "trace_id",
            "skill_id",
            "signature",
            "operation_id",
            "request_digest",
            "previous_report",
            "proposed_report",
            "previous_control",
            "proposed_control",
            "transaction_digest",
        },
        "journal",
    )
    _check(type(body["schema"]) is int and body["schema"] == 1, "Unknown journal version")
    _check(
        body["kind"] in ("INIT", "ADOPT", "RESERVE", "APPEND", "RECORD_REFUSAL"),
        "Unknown journal kind",
    )
    _check(canonical_bytes(body) == raw, "Journal is not canonical JSON")
    actual = body["transaction_digest"]
    _digest(actual)
    unsigned = {key: value for key, value in body.items() if key != "transaction_digest"}
    _check(
        digest(TRANSACTION_DOMAIN + canonical_bytes(unsigned)) == actual,
        "Transaction digest mismatch",
    )
    before_report = _snapshot(body["previous_report"], REPORT_LIMIT, optional=True)
    after_report = _snapshot(body["proposed_report"], REPORT_LIMIT)
    before_control = _snapshot(body["previous_control"], CONTROL_LIMIT, optional=True)
    after_control = _snapshot(body["proposed_control"], CONTROL_LIMIT)
    _transition(body, before_report, after_report, before_control, after_control)
    return body, before_report, after_report, before_control, after_control


def _transition(
    body: dict, old_report: bytes | None, new_report: bytes, old_raw: bytes | None, new_raw: bytes
) -> None:
    new = _control(new_raw)
    _check(
        all(body[k] == new[k] for k in ("trace_id", "skill_id", "signature")),
        "Journal/control identity mismatch",
    )
    proposed = _control_report(new, new_report)
    _check(new["state"] == "INITIALIZED", "Transaction must produce initialized control")
    kind = body["kind"]
    if kind == "ADOPT":
        _check(
            old_raw is None and old_report == new_report,
            "Adoption must preserve exact report bytes and create control",
        )
        _check(
            all(entry["state"] == "LEGACY" for entry in new["operations"].values()),
            "Adoption contains nonlegacy operations",
        )
        _check(
            all(
                entry["result_report_digest"] == digest(new_report)
                for entry in new["operations"].values()
            ),
            "Adoption result digest mismatch",
        )
        _check(
            body["operation_id"] is None and body["request_digest"] is None,
            "Adoption has execution identity",
        )
        return
    _check(old_raw is not None, "Previous control is required")
    old = _control(old_raw)
    _check(
        all(
            old[k] == new[k]
            for k in ("schema", "trace_id", "skill_id", "signature", "source_digest")
        ),
        "Immutable control metadata changed",
    )
    prior = _control_report(old, old_report)
    if kind == "INIT":
        _check(
            old["state"] == "NEW" and not proposed["runs"] and not new["operations"],
            "Invalid initialization",
        )
        _check(
            body["operation_id"] is None and body["request_digest"] is None,
            "Initialization has execution identity",
        )
        return
    _check(old["state"] == "INITIALIZED", "Execution requires initialized control")
    op_id = _uuid(body["operation_id"])
    _digest(body["request_digest"])
    _check(op_id in new["operations"], "Intended operation is missing")
    new_entry = new["operations"][op_id]
    _check(new_entry["request_digest"] == body["request_digest"], "Journal request mismatch")
    _check(
        {k: v for k, v in old["operations"].items() if k != op_id}
        == {k: v for k, v in new["operations"].items() if k != op_id},
        "Unrelated operation metadata changed",
    )
    if kind == "RESERVE":
        _check(
            op_id not in old["operations"]
            and new_entry["state"] == "RESERVED"
            and old_report == new_report,
            "Invalid reservation",
        )
        request = new_entry["request"]
        _check(
            request["expected_report_digest"] in (None, digest(old_report)),
            "Reservation snapshot is stale",
            "STALE_TRACE_STATE",
        )
        _check(
            capacity_available(new_report, new), "Insufficient reserved capacity", "TRACE_CAPACITY"
        )
        return
    _check(op_id in old["operations"], "Operation was never reserved")
    old_entry = old["operations"][op_id]
    _check(old_entry["state"] == "RESERVED", "Only a reserved operation may finish")
    stable = ("request", "request_digest", "grant_digest", "row_budget", "control_budget")
    _check(all(old_entry[k] == new_entry[k] for k in stable), "Reserved operation binding changed")
    if kind == "RECORD_REFUSAL":
        _check(
            new_entry["state"] == "REFUSED" and old_report == new_report,
            "Invalid refusal transition",
        )
        return
    _check(new_entry["state"] == "COMMITTED", "Append must commit its operation")
    _check(
        len(proposed["runs"]) == len(prior["runs"]) + 1
        and canonical_bytes(proposed["runs"][:-1]) == canonical_bytes(prior["runs"]),
        "Append rewrites history",
    )
    row = proposed["runs"][-1]
    _check(
        new_entry["run_index"] == len(prior["runs"])
        and new_entry["result_report_digest"] == digest(new_report),
        "Append index/result binding mismatch",
    )
    _check(
        len(canonical_bytes(row)) <= old_entry["row_budget"] and row["findings_count"] == 0,
        "Run exceeds its evaluation contract",
    )
    request = old_entry["request"]
    _check(
        len(row["output"]["path"].encode("utf-8")) <= request["evaluator"]["max_output_path_bytes"],
        "Output exceeds its reserved path bound",
    )
    _check(
        request["expected_report_digest"] in (None, digest(old_report)),
        "Trace changed during evaluation",
        "STALE_TRACE_STATE",
    )


def decode_journal(raw: bytes) -> Result[tuple, TraceError]:
    try:
        return Ok(_journal(raw))
    except TraceError as exc:
        return Err(exc)
