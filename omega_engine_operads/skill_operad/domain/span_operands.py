from __future__ import annotations

"""span_operands.py
================
Clean Architecture Domain Models for Text Spans as Multicategory Operands.

Enforces:
1. Exact UTF-8 byte span boundaries without BOM (RULE_UTF8_MOJIBAKE_CLEANLINESS_001).
2. Content-addressable SHA-256 integrity digests for all parsed spans.
3. Sort mapping to ADMITTED_FINITE_COLOURS (State, Code, Contract, Proof, Receipt, Audit, Diagram, Ledger, Paper, Post).
4. Strict Value Object exact-type equality (type(self) is type(other)).
5. Operadic multi-ary evaluation over span operands.

AuthorityEffect: None.
"""
import hashlib
import re
from dataclasses import dataclass, field
from typing import Callable, Sequence
from .colours import ADMITTED_FINITE_COLOURS, Colour
from .errors import ArityMismatchError, DomainError, IllTypedCompositionError, InvalidColourError
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .span_operand import SpanOperand
from .document_span_partition import DocumentSpanPartition
from .span_operands_support import _infer_colour_from_heading
from .span_operands_support import partition_markdown_document
from .span_multicategory_morphism import SpanMulticategoryMorphism
