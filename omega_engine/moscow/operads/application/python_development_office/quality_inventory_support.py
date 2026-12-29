from __future__ import annotations

import ast
import fnmatch
import hashlib
import re
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from omega_engine.moscow.operads.application.python_development_office.test_receipt_verification import (
    ReceiptVerificationRequest,
    verify_test_execution_receipts,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.python_development_office.quality_errors import (
    QualityInventoryExecutionError,
)
from omega_engine.moscow.operads.domain.python_development_office.quality_inventory import (
    FileQualityRecord,
    FunctionMetrics,
    PythonQualityPolicy,
    QualityFinding,
    QualityInventoryReceipt,
    TestTierEvidence,
)
from omega_engine.moscow.operads.domain.python_development_office.quality_ports import (
    ComplexityAnalyzer,
    PythonInventoryRepository,
    TestExecutionReceiptRepository,
    UtcClock,
)

_CONTROL_NODES = (
    ast.If,
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.With,
    ast.AsyncWith,
    ast.Try,
    ast.Match,
)
_C901_VALUE = re.compile("\\((\\d+)\\s*>\\s*(\\d+)\\)")


def _matches(path: str, patterns: tuple[str, ...]) -> bool:
    normalized = path.replace("\\", "/")
    pure_path = PurePosixPath(normalized)
    return any(
        (
            fnmatch.fnmatchcase(normalized, pattern) or pure_path.match(pattern)
            for pattern in patterns
        )
    )


def _argument_count(node: ast.FunctionDef | ast.AsyncFunctionDef) -> int:
    arguments = node.args
    count = (
        len(arguments.posonlyargs)
        + len(arguments.args)
        + len(arguments.kwonlyargs)
        + int(arguments.vararg is not None)
        + int(arguments.kwarg is not None)
    )
    positional = (*arguments.posonlyargs, *arguments.args)
    if positional and positional[0].arg in {"self", "cls"}:
        count -= 1
    return count


def _max_control_depth(node: ast.AST) -> int:
    """Return control nesting depth without charging nested function bodies to parents."""

    def visit(current: ast.AST, depth: int, root: ast.AST) -> int:
        if current is not root and isinstance(current, (ast.FunctionDef, ast.AsyncFunctionDef)):
            return depth
        next_depth = depth + 1 if isinstance(current, _CONTROL_NODES) else depth
        child_depths = [visit(child, next_depth, root) for child in ast.iter_child_nodes(current)]
        return max((next_depth, *child_depths))

    return visit(node, 0, node)


def _function_name(node: ast.FunctionDef | ast.AsyncFunctionDef, parents: tuple[str, ...]) -> str:
    return ".".join((*parents, node.name))


def _function_metrics(tree: ast.AST) -> tuple[FunctionMetrics, ...]:
    metrics: list[FunctionMetrics] = []

    def collect(node: ast.AST, parents: tuple[str, ...]) -> None:
        for child in ast.iter_child_nodes(node):
            if isinstance(child, ast.ClassDef):
                collect(child, (*parents, child.name))
                continue
            if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
                end_line = child.end_lineno or child.lineno
                metrics.append(
                    FunctionMetrics(
                        qualified_name=_function_name(child, parents),
                        line=child.lineno,
                        span=end_line - child.lineno + 1,
                        nesting_depth=_max_control_depth(child),
                        arguments=_argument_count(child),
                    )
                )
                collect(child, (*parents, child.name))
                continue
            collect(child, parents)

    collect(tree, ())
    return tuple(metrics)


def _c901_actual(message: str) -> int | None:
    match = _C901_VALUE.search(message)
    return int(match.group(1)) if match else None


def _source_inventory_digest(records: list[FileQualityRecord]) -> str:
    digest = hashlib.sha256()
    for record in sorted(records, key=lambda item: item.path):
        digest.update(record.path.encode("utf-8"))
        digest.update(b"\x00")
        digest.update(record.source_sha256.encode("ascii"))
        digest.update(b"\n")
    return digest.hexdigest()
