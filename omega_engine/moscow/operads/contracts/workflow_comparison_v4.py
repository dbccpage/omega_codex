"""Structured-output rerun within the original pilot's remaining authority."""
from typing import Annotated, Literal
from pydantic import Field
from .workflow_comparison_v3 import WorkflowComparisonRequestV3

FAILED_RECEIPT = "sha256:eda75d12669f4aa0b7ad15a420785abe6791bb9d73b438de6f11396cc29bb9ee"


class WorkflowComparisonRequestV4(WorkflowComparisonRequestV3):
    schema_version: Literal["oeop.workflow-comparison-request.v4"] = "oeop.workflow-comparison-request.v4"
    max_calls: Annotated[int, Field(ge=1, le=44)] = 44
    max_cost_microusd: Annotated[int, Field(ge=1, le=8303232)] = 8303232
    batch_size: Literal[5] = 5
    prior_receipt_digest: Literal[FAILED_RECEIPT] = FAILED_RECEIPT


def batch_response_format(documents):
    """Closed shape from public case IDs only; expected findings never enter it."""
    cases = documents["cases"]
    ids = [case["case_id"] for case in cases]
    if (not 1 <= len(ids) <= 5 or any(type(i) is not str or not i for i in ids)
            or len(set(ids)) != len(ids)):
        raise ValueError("STRUCTURED_BATCH_IDENTITIES_INVALID")
    finding = {"type":"object", "properties":{
        "gate":{"type":"string","enum":["G3-hype"]},
        "severity":{"type":"string","enum":["WARN"]},
        "path":{"type":"string"}, "line":{"type":"integer"},
        "message":{"type":"string"}},
        "required":["gate","severity","path","line","message"], "additionalProperties":False}
    schema = {"type":"object", "properties":{i:{"type":"array","items":finding} for i in ids},
        "required":ids, "additionalProperties":False}
    return {"type":"json_schema", "json_schema":{"name":"claim_hygiene_batch", "strict":True, "schema":schema}}
