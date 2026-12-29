"""Stable trace wire limits and runtime artifact ownership."""

import re

TRACE_REPORT_NAME = "evidence_trace.json"
TRACE_CONTROL_NAME = "evidence_trace.control.json"
TRACE_PENDING_NAME = "evidence_trace.pending.json"
TRACE_LOCK_NAME = "evidence_trace.json.lock"
REPORT_LIMIT = 1024 * 1024
CONTROL_LIMIT = 2 * 1024 * 1024
JOURNAL_LIMIT = 10 * 1024 * 1024
ROW_LIMIT = 64 * 1024
REQUEST_LIMIT = 16 * 1024
REFUSAL_LIMIT = 4096
CONTROL_GROWTH = REQUEST_LIMIT + REFUSAL_LIMIT + 2048
CONTROL_SCHEMA = "omega.operad.trace.control.v1"
TRANSACTION_DOMAIN = b"oeop.trace.transaction.v1\0"
_NAMES = (TRACE_REPORT_NAME, TRACE_CONTROL_NAME, TRACE_PENDING_NAME, TRACE_LOCK_NAME)
_STAGING = re.compile(
    r"^\.(evidence_trace(?:\.control|\.pending)?\.json)\.oeop-trace-[0-9a-f]{32}\.tmp$"
)


def is_trace_runtime_name(name: str) -> bool:
    normalized = name.casefold().split(":", 1)[0].rstrip(" .")
    return normalized in _NAMES or _STAGING.fullmatch(normalized) is not None
