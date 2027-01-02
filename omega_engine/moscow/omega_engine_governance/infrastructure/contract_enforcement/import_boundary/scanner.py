"""Pure source scanner for forbidden contract imports."""

from __future__ import annotations

import ast
import warnings
from collections.abc import Iterable, Mapping

from .abstract_values import (
    _ACTIVE_VALUE_INTERNER,
    _AnalysisLimit,
    _ValueInterner,
)
from .analyzer import ImportBoundaryAnalyzer
from .reports import ImportBoundaryViolation, _is_deleted_target, _violation


def _sort_violations(
    violations: Iterable[ImportBoundaryViolation],
) -> tuple[ImportBoundaryViolation, ...]:
    unique = {
        (
            item.path,
            item.line,
            item.column,
            item.code,
            item.target,
            item.detail,
        ): item
        for item in violations
    }
    return tuple(
        sorted(
            unique.values(),
            key=lambda item: (
                item.path.encode("utf-8"),
                item.line,
                item.column,
                item.code,
                item.target,
                item.detail,
            ),
        )
    )


def scan_forbidden_contract_imports(
    source: str | bytes,
    *,
    source_path: str = "<memory>",
) -> tuple[ImportBoundaryViolation, ...]:
    """Parse one source unit and return typed findings without executing it."""

    if isinstance(source, bytes):
        try:
            source = source.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            return (
                _violation(
                    path=source_path,
                    node=None,
                    code="SOURCE_DECODE_ERROR",
                    target="",
                    detail=str(exc),
                ),
            )
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", SyntaxWarning)
            tree = ast.parse(source, filename=source_path)
            # ast.parse compiles with PyCF_ONLY_AST, which skips the
            # future-statement check.  A module whose `from __future__ import`
            # sits below another statement parses cleanly here and is still
            # refused by the import machinery, so the gate reported CLEAN on a
            # file Python could not load.  Compiling the tree we already have
            # runs that check without re-parsing the source: same verdict as
            # compile(source, ...) at roughly a quarter of the cost, which
            # matters against this gate's 180s catalog budget.
            compile(tree, source_path, "exec")
    except SyntaxError as exc:
        return (
            _violation(
                path=source_path,
                node=None,
                code="PYTHON_SYNTAX_ERROR",
                target="",
                detail=exc.msg,
                line=max(exc.lineno or 0, 0),
                column=max(exc.offset or 0, 0),
            ),
        )
    except RecursionError:
        return (
            _violation(
                path=source_path,
                node=None,
                code="ANALYSIS_LIMIT_EXCEEDED",
                target="",
                detail="parser recursion limit exceeded",
            ),
        )

    interner_token = _ACTIVE_VALUE_INTERNER.set(_ValueInterner())
    analyzer = ImportBoundaryAnalyzer(path=source_path)
    try:
        violations = analyzer.run(tree)
    except _AnalysisLimit as exc:
        violations = [
            *analyzer.violations,
            _violation(
                path=source_path,
                node=exc.node,
                code="ANALYSIS_LIMIT_EXCEEDED",
                target="",
                detail=exc.reason,
            ),
        ]
    except RecursionError:
        violations = [
            *analyzer.violations,
            _violation(
                path=source_path,
                node=None,
                code="ANALYSIS_LIMIT_EXCEEDED",
                target="",
                detail="analysis recursion limit exceeded",
            ),
        ]
    finally:
        _ACTIVE_VALUE_INTERNER.reset(interner_token)
    return _sort_violations(violations)


def validate_lazy_export_targets(
    targets: Mapping[str, object],
    *,
    source_path: str = "<lazy-exports>",
) -> tuple[ImportBoundaryViolation, ...]:
    """Validate an already-materialized lazy-export mapping."""

    violations: list[ImportBoundaryViolation] = []
    for export_name in sorted(targets, key=lambda value: value.encode("utf-8")):
        target = targets[export_name]
        if not isinstance(target, str):
            violations.append(
                _violation(
                    path=source_path,
                    node=None,
                    code="INVALID_LAZY_EXPORT_TARGET",
                    target=repr(target),
                    detail=f"lazy export {export_name!r} target must be a module string",
                )
            )
        elif _is_deleted_target(target):
            violations.append(
                _violation(
                    path=source_path,
                    node=None,
                    code="FORBIDDEN_LAZY_EXPORT_TARGET",
                    target=target,
                    detail=f"lazy export {export_name!r} targets the deleted namespace",
                )
            )
    return _sort_violations(violations)
