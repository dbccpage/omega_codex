"""schemas.py — JSON Schema and GBNF grammar contracts for Challenge C005.

Defines strict structured output schemas and corresponding GBNF grammar
definitions for consistency certificates and cycle repairs. The answer-shape
check is native (``c005_validate_schema``).
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

# JSON Schema for C001 Consistency Verdict and Certificate
CONSISTENCY_JSON_SCHEMA: dict[str, Any] = {
    "name": "consistency_verdict",
    "strict": True,
    "schema": {
        "type": "object",
        "properties": {
            "verdict": {
                "type": "string",
                "enum": ["CONSISTENT", "INCONSISTENT"],
                "description": "Whether the given linear difference relations have a valid integer potential.",
            },
            "certificate": {
                "type": "object",
                "additionalProperties": {"type": "string"},
                "description": "Map from item identifier to integer potential string, or cycle obstruction.",
            },
        },
        "required": ["verdict", "certificate"],
        "additionalProperties": False,
    },
}

# JSON Schema for C004 Cycle Repair Solution
CYCLE_REPAIR_JSON_SCHEMA: dict[str, Any] = {
    "name": "cycle_repair_solution",
    "strict": True,
    "schema": {
        "type": "object",
        "properties": {
            "status": {
                "type": "string",
                "enum": ["SOLVED", "UNPARSEABLE"],
                "description": "Status of the cycle repair.",
            },
            "repaired": {
                "array": "array",
                "type": "array",
                "items": {"type": "string"},
                "description": "Repaired integer claims in cyclic order summing to zero.",
            },
            "weighted_l1": {
                "type": "string",
                "description": "Weighted L1 distance between initial and repaired claims.",
            },
        },
        "required": ["status", "repaired", "weighted_l1"],
        "additionalProperties": False,
    },
}

# GBNF Grammars
CONSISTENCY_GBNF_GRAMMAR: str = r"""root ::= "{" ws "\"verdict\":" ws verdict_val "," ws "\"certificate\":" ws cert_obj "}" ws
verdict_val ::= "\"CONSISTENT\"" | "\"INCONSISTENT\""
cert_obj ::= "{" ws (pair ("," ws pair)*)? "}" ws
pair ::= string ":" ws integer_str
string ::= "\"" [a-zA-Z0-9_]+ "\""
integer_str ::= "\"" ("-"? [0-9]+) "\""
ws ::= [ \t\n\r]*
"""

CYCLE_REPAIR_GBNF_GRAMMAR: str = r"""root ::= "{" ws "\"status\":" ws "\"SOLVED\"," ws "\"repaired\":" ws int_array "," ws "\"weighted_l1\":" ws integer_str "}" ws
int_array ::= "[" ws (integer_str ("," ws integer_str)*)? "]" ws
integer_str ::= "\"" ("-"? [0-9]+) "\""
ws ::= [ \t\n\r]*
"""


__all__ = [
    "CONSISTENCY_GBNF_GRAMMAR",
    "CONSISTENCY_JSON_SCHEMA",
    "CYCLE_REPAIR_GBNF_GRAMMAR",
    "CYCLE_REPAIR_JSON_SCHEMA",
]
