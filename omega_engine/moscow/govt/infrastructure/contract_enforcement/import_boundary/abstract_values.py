"""Immutable abstract values and budgets for static import analysis."""

from __future__ import annotations

import ast
from collections.abc import Iterable
from contextvars import ContextVar
from dataclasses import dataclass, field

from .policy import (
    _BUILTINS_MODULE,
    _DICT_FUNCTION,
    _DICT_IOR,
    _DICT_SETDEFAULT,
    _DICT_SETITEM,
    _DICT_UPDATE,
    _DYNAMIC_IMPORT,
    _GETATTR_FUNCTION,
    _IMPORTLIB_MODULE,
    _INDETERMINATE,
    _LAZY_EXPORTS_KEY_CALL,
    _LAZY_EXPORTS_KIND,
    _LAZY_EXPORTS_UPDATE,
    _MAPPING_KEY_DELETE,
    _MAPPING_READ_ONLY,
    _MAPPING_UNSUPPORTED,
    _MAX_ABSTRACT_ALTERNATIVES,
    _MAX_ANALYSIS_WORK,
    _MAX_AST_NESTING,
    _READ_ONLY_FUNCTION,
    _SYS_MODULE,
    _SYS_MODULES,
    _SYS_MODULES_KEY_CALL,
    _SYS_MODULES_UPDATE,
)


@dataclass(frozen=True, slots=True)
class _MapEntry:
    key: _Value
    value: _Value


class _ValueInterner:
    __slots__ = ("_identifiers", "_next_identifier")

    def __init__(self) -> None:
        self._identifiers: dict[object, int] = {}
        self._next_identifier = 0

    def intern(self, key: object) -> int:
        identifier = self._identifiers.get(key)
        if identifier is not None:
            return identifier
        self._next_identifier += 1
        identifier = self._next_identifier
        self._identifiers[key] = identifier
        return identifier


_DEFAULT_VALUE_INTERNER = _ValueInterner()
_ACTIVE_VALUE_INTERNER: ContextVar[_ValueInterner] = ContextVar(
    "contract_import_boundary_value_interner",
    default=_DEFAULT_VALUE_INTERNER,
)


def _value_token(value: _Value) -> tuple[_ValueInterner, int]:
    return value._interner, value._canonical_id


@dataclass(frozen=True, slots=True, eq=False)
class _Value:
    kinds: frozenset[str] = frozenset()
    strings: frozenset[str] = frozenset()
    integers: frozenset[int] = frozenset()
    sequences: tuple[tuple[_Value, ...], ...] = ()
    mappings: tuple[tuple[_MapEntry, ...], ...] = ()
    _interner: _ValueInterner = field(init=False, repr=False, compare=False)
    _canonical_id: int = field(init=False, repr=False, compare=False)
    _sequence_ids: tuple[int, ...] = field(init=False, repr=False, compare=False)
    _mapping_ids: tuple[int, ...] = field(init=False, repr=False, compare=False)
    _cached_hash: int = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        interner = _ACTIVE_VALUE_INTERNER.get()
        sequence_ids = tuple(
            interner.intern(("sequence-v1", tuple(_value_token(item) for item in sequence)))
            for sequence in self.sequences
        )
        mapping_ids = tuple(
            interner.intern(
                (
                    "mapping-v1",
                    tuple(
                        (_value_token(entry.key), _value_token(entry.value)) for entry in mapping
                    ),
                )
            )
            for mapping in self.mappings
        )
        canonical_id = interner.intern(
            (
                "value-v1",
                self.kinds,
                self.strings,
                self.integers,
                sequence_ids,
                mapping_ids,
            )
        )
        object.__setattr__(self, "_interner", interner)
        object.__setattr__(self, "_canonical_id", canonical_id)
        object.__setattr__(self, "_sequence_ids", sequence_ids)
        object.__setattr__(self, "_mapping_ids", mapping_ids)
        object.__setattr__(self, "_cached_hash", hash((interner, canonical_id)))

    def __hash__(self) -> int:
        return self._cached_hash

    def __eq__(self, other: object) -> bool:
        if self is other:
            return True
        return (
            isinstance(other, _Value)
            and self._interner is other._interner
            and self._canonical_id == other._canonical_id
        )


@dataclass(frozen=True, slots=True)
class _ExpandedCall:
    positional: tuple[_Value, ...]
    keywords: tuple[tuple[str, _Value], ...]

    def argument(self, position: int, keyword: str) -> _Value:
        if len(self.positional) > position:
            return self.positional[position]
        return dict(self.keywords).get(keyword, _UNKNOWN)


_UNKNOWN = _Value()


class _AnalysisLimit(RuntimeError):
    def __init__(self, node: ast.AST | None, reason: str) -> None:
        self.node = node
        self.reason = reason
        super().__init__(reason)


@dataclass(slots=True)
class _Budget:
    work: int = 0

    def spend(self, node: ast.AST | None, amount: int = 1) -> None:
        self.work += amount
        if self.work > _MAX_ANALYSIS_WORK:
            raise _AnalysisLimit(node, "abstract-analysis work budget exceeded")

    def check_depth(self, node: ast.AST, depth: int) -> None:
        if depth > _MAX_AST_NESTING:
            raise _AnalysisLimit(node, "AST nesting budget exceeded")

    def check_alternatives(self, node: ast.AST, count: int) -> None:
        if count > _MAX_ABSTRACT_ALTERNATIVES:
            raise _AnalysisLimit(node, "abstract-value alternative budget exceeded")


def _base_environment() -> dict[str, _Value]:
    environment = {
        "__import__": _Value(kinds=frozenset({_DYNAMIC_IMPORT})),
        "dict": _Value(kinds=frozenset({_DICT_FUNCTION})),
        "getattr": _Value(kinds=frozenset({_GETATTR_FUNCTION})),
    }
    for name in (
        "all",
        "any",
        "bool",
        "frozenset",
        "hash",
        "id",
        "isinstance",
        "iter",
        "len",
        "list",
        "max",
        "min",
        "repr",
        "set",
        "sorted",
        "str",
        "tuple",
    ):
        environment[name] = _Value(kinds=frozenset({_READ_ONLY_FUNCTION}))
    return environment


_READ_ONLY_BUILTINS = frozenset(
    {
        "all",
        "any",
        "bool",
        "frozenset",
        "hash",
        "id",
        "isinstance",
        "iter",
        "len",
        "list",
        "max",
        "min",
        "repr",
        "set",
        "sorted",
        "str",
        "tuple",
    }
)
_READ_ONLY_MAPPING_ATTRIBUTES = frozenset(
    {
        "__contains__",
        "__getitem__",
        "__iter__",
        "__len__",
        "__reversed__",
        "copy",
        "get",
        "items",
        "keys",
        "values",
    }
)
_MUTATING_MAPPING_ATTRIBUTES = frozenset(
    {"__delitem__", "__ior__", "__setitem__", "pop", "setdefault", "update"}
)


def _builtins_attribute_kinds(attributes: frozenset[str]) -> set[str]:
    result: set[str] = set()
    bindings = {
        "__import__": _DYNAMIC_IMPORT,
        "dict": _DICT_FUNCTION,
        "getattr": _GETATTR_FUNCTION,
    }
    result.update(bindings[name] for name in attributes & bindings.keys())
    if attributes & _READ_ONLY_BUILTINS:
        result.add(_READ_ONLY_FUNCTION)
    return result


def _dict_attribute_kinds(attributes: frozenset[str]) -> set[str]:
    bindings = {
        "__ior__": _DICT_IOR,
        "__setitem__": _DICT_SETITEM,
        "setdefault": _DICT_SETDEFAULT,
        "update": _DICT_UPDATE,
    }
    return {bindings[name] for name in attributes & bindings.keys()}


def _sensitive_mapping_attribute_kinds(
    attributes: frozenset[str], *, lazy_exports: bool
) -> set[str]:
    result: set[str] = set()
    if attributes & {"setdefault", "__setitem__"}:
        result.add(_LAZY_EXPORTS_KEY_CALL if lazy_exports else _SYS_MODULES_KEY_CALL)
    if attributes & {"update", "__ior__"}:
        result.add(_LAZY_EXPORTS_UPDATE if lazy_exports else _SYS_MODULES_UPDATE)
    if attributes & {"pop", "__delitem__"}:
        result.add(_MAPPING_KEY_DELETE)
    return result


def _mapping_support_kinds(attributes: frozenset[str]) -> set[str]:
    result: set[str] = set()
    if attributes & _READ_ONLY_MAPPING_ATTRIBUTES:
        result.add(_MAPPING_READ_ONLY)
    supported = _READ_ONLY_MAPPING_ATTRIBUTES | _MUTATING_MAPPING_ATTRIBUTES
    if attributes - supported:
        result.add(_MAPPING_UNSUPPORTED)
    return result


def _attribute_kinds(base_kinds: frozenset[str], attributes: frozenset[str]) -> frozenset[str]:
    result: set[str] = set()
    if _IMPORTLIB_MODULE in base_kinds and "import_module" in attributes:
        result.add(_DYNAMIC_IMPORT)
    if _BUILTINS_MODULE in base_kinds:
        result.update(_builtins_attribute_kinds(attributes))
    if _DICT_FUNCTION in base_kinds:
        result.update(_dict_attribute_kinds(attributes))
    if _SYS_MODULE in base_kinds and "modules" in attributes:
        result.add(_SYS_MODULES)
    if _SYS_MODULES in base_kinds:
        result.update(_sensitive_mapping_attribute_kinds(attributes, lazy_exports=False))
    if _LAZY_EXPORTS_KIND in base_kinds:
        result.update(_sensitive_mapping_attribute_kinds(attributes, lazy_exports=True))
    if base_kinds & {_SYS_MODULES, _LAZY_EXPORTS_KIND}:
        result.update(_mapping_support_kinds(attributes))
    return frozenset(result)


def _value_with_kind(value: _Value, kind: str) -> _Value:
    return _Value(
        kinds=value.kinds | frozenset({kind}),
        strings=value.strings,
        integers=value.integers,
        sequences=value.sequences,
        mappings=value.mappings,
    )


def _merge_values(values: Iterable[_Value], *, budget: _Budget, node: ast.AST) -> _Value:
    kinds: set[str] = set()
    strings: set[str] = set()
    integers: set[int] = set()
    sequences: list[tuple[_Value, ...]] = []
    mappings: list[tuple[_MapEntry, ...]] = []
    seen_sequences: set[tuple[_ValueInterner, int]] = set()
    seen_mappings: set[tuple[_ValueInterner, int]] = set()
    for value in values:
        budget.spend(node)
        kinds.update(value.kinds)
        strings.update(value.strings)
        integers.update(value.integers)
        for sequence, key in zip(value.sequences, value._sequence_ids, strict=True):
            canonical = (value._interner, key)
            if canonical not in seen_sequences:
                seen_sequences.add(canonical)
                sequences.append(sequence)
        for mapping, key in zip(value.mappings, value._mapping_ids, strict=True):
            canonical = (value._interner, key)
            if canonical not in seen_mappings:
                seen_mappings.add(canonical)
                mappings.append(mapping)
        alternative_count = (
            len(kinds) + len(strings) + len(integers) + len(sequences) + len(mappings)
        )
        if alternative_count > _MAX_ABSTRACT_ALTERNATIVES:
            return _Value(kinds=frozenset({*kinds, _INDETERMINATE}))
    return _Value(
        kinds=frozenset(kinds),
        strings=frozenset(strings),
        integers=frozenset(integers),
        sequences=tuple(sequences),
        mappings=tuple(mappings),
    )


def _expression_children(node: ast.AST) -> tuple[ast.expr, ...]:
    """Return direct expression dependencies without entering nested scopes."""

    result: list[ast.expr] = []
    stack = list(reversed(list(ast.iter_child_nodes(node))))
    while stack:
        child = stack.pop()
        if isinstance(child, ast.expr):
            result.append(child)
        elif isinstance(child, (ast.stmt, ast.comprehension, ast.arguments)):
            continue
        else:
            stack.extend(reversed(list(ast.iter_child_nodes(child))))
    return tuple(result)


def _scope_body(scope: ast.AST) -> tuple[ast.AST, ...]:
    if isinstance(scope, ast.Lambda):
        return (scope.body,)
    return tuple(getattr(scope, "body", ()))


def _bound_import_value(module: str, imported: str | None = None) -> _Value:
    kind: str | None = None
    if imported is None:
        kind = {
            "builtins": _BUILTINS_MODULE,
            "importlib": _IMPORTLIB_MODULE,
            "sys": _SYS_MODULE,
        }.get(module)
    elif module == "importlib" and imported == "import_module":
        kind = _DYNAMIC_IMPORT
    elif module == "sys" and imported == "modules":
        kind = _SYS_MODULES
    elif module == "builtins":
        kind = {
            "__import__": _DYNAMIC_IMPORT,
            "dict": _DICT_FUNCTION,
            "getattr": _GETATTR_FUNCTION,
        }.get(imported)
        if imported in {
            "all",
            "any",
            "bool",
            "frozenset",
            "hash",
            "id",
            "isinstance",
            "iter",
            "len",
            "list",
            "max",
            "min",
            "repr",
            "set",
            "sorted",
            "str",
            "tuple",
        }:
            kind = _READ_ONLY_FUNCTION
    return _UNKNOWN if kind is None else _Value(kinds=frozenset({kind}))


def _parameter_names(arguments: ast.arguments) -> set[str]:
    names = {
        argument.arg
        for argument in (
            *arguments.posonlyargs,
            *arguments.args,
            *arguments.kwonlyargs,
        )
    }
    if arguments.vararg is not None:
        names.add(arguments.vararg.arg)
    if arguments.kwarg is not None:
        names.add(arguments.kwarg.arg)
    return names
