"""Sensitive-call and mapping-mutation analysis."""

from __future__ import annotations

import ast
from collections.abc import Iterable

from .abstract_values import (
    _UNKNOWN,
    _AnalysisLimit,
    _Budget,
    _ExpandedCall,
    _MapEntry,
    _Value,
    _value_token,
    _ValueInterner,
)
from .policy import (
    _DICT_IOR,
    _DICT_SETDEFAULT,
    _DICT_SETITEM,
    _DICT_UPDATE,
    _DYNAMIC_IMPORT,
    _GETATTR_FUNCTION,
    _INDETERMINATE,
    _LAZY_EXPORTS_KEY_CALL,
    _LAZY_EXPORTS_KIND,
    _LAZY_EXPORTS_UPDATE,
    _MAPPING_KEY_DELETE,
    _MAX_ABSTRACT_ALTERNATIVES,
    _MAX_ABSTRACT_TEXT,
    _SYS_MODULES,
    _SYS_MODULES_KEY_CALL,
    _SYS_MODULES_UPDATE,
)
from .reports import ImportBoundaryViolation, _is_deleted_target, _violation


class SensitiveCallAnalysis:
    def __init__(self, *, path: str) -> None:
        self.path = path
        self.budget = _Budget()
        self.violations: list[ImportBoundaryViolation] = []
        self._class_lexical_parent: dict[str, _Value] | None = None

    def _append_targets(
        self,
        node: ast.AST,
        code: str,
        targets: Iterable[str],
        detail: str,
    ) -> None:
        for target in sorted(set(targets), key=lambda value: value.encode("utf-8")):
            if _is_deleted_target(target):
                self.violations.append(
                    _violation(
                        path=self.path,
                        node=node,
                        code=code,
                        target=target,
                        detail=detail,
                    )
                )

    def _require_determinate(self, node: ast.AST, value: _Value) -> None:
        if _INDETERMINATE in value.kinds:
            raise _AnalysisLimit(
                node,
                "security-sensitive value exceeded the abstract alternative budget",
            )

    def _record_indeterminate(self, node: ast.AST, detail: str) -> None:
        self.violations.append(
            _violation(
                path=self.path,
                node=node,
                code="ANALYSIS_INDETERMINATE",
                target="",
                detail=detail,
            )
        )

    @staticmethod
    def _required_sensitive_fields(
        function_kinds: frozenset[str],
    ) -> set[tuple[int, str]]:
        bindings = (
            (_DYNAMIC_IMPORT, {(0, "name")}),
            (_GETATTR_FUNCTION, {(0, "object"), (1, "name")}),
            (_SYS_MODULES_KEY_CALL, {(0, "key")}),
            (_LAZY_EXPORTS_KEY_CALL, {(1, "value")}),
            (_DICT_SETITEM, {(0, "self"), (1, "key"), (2, "value")}),
            (_DICT_IOR, {(0, "self"), (1, "value")}),
            (_DICT_UPDATE, {(0, "self")}),
            (_DICT_SETDEFAULT, {(0, "self"), (1, "key")}),
            (_MAPPING_KEY_DELETE, {(0, "key")}),
        )
        return {field for kind, fields in bindings if kind in function_kinds for field in fields}

    @staticmethod
    def _required_fields_are_bound(
        positional: list[_Value],
        keywords: dict[str, _Value],
        required_fields: set[tuple[int, str]],
        explicit_keyword_names: set[str],
    ) -> bool:
        available_keywords = keywords.keys() | explicit_keyword_names
        return all(
            len(positional) > position or keyword in available_keywords
            for position, keyword in required_fields
        )

    def _unknown_carrier_is_irrelevant(
        self,
        variants: list[tuple[list[_Value], dict[str, _Value]]],
        required_fields: set[tuple[int, str]],
        explicit_keyword_names: set[str],
        consumes_all_carriers: bool,
    ) -> bool:
        return not consumes_all_carriers and all(
            self._required_fields_are_bound(
                positional, keywords, required_fields, explicit_keyword_names
            )
            for positional, keywords in variants
        )

    def _expand_starred_argument(
        self,
        argument: ast.Starred,
        value: _Value,
        variants: list[tuple[list[_Value], dict[str, _Value]]],
    ) -> list[tuple[list[_Value], dict[str, _Value]]] | None:
        expanded: list[tuple[list[_Value], dict[str, _Value]]] = []
        for positional, keywords in variants:
            for sequence in value.sequences:
                self.budget.spend(argument)
                expanded.append(([*positional, *sequence], dict(keywords)))
                if len(expanded) > _MAX_ABSTRACT_ALTERNATIVES:
                    self._record_indeterminate(
                        argument,
                        "sensitive call *args expansion exceeded the alternative budget",
                    )
                    return None
        return expanded

    def _expand_positional_arguments(
        self,
        node: ast.Call,
        values: dict[int, _Value],
        required_fields: set[tuple[int, str]],
        explicit_keyword_names: set[str],
        consumes_all_carriers: bool,
    ) -> list[tuple[list[_Value], dict[str, _Value]]] | None:
        variants: list[tuple[list[_Value], dict[str, _Value]]] = [([], {})]
        for argument in node.args:
            value = values.get(id(argument), _UNKNOWN)
            if not isinstance(argument, ast.Starred):
                for positional, _ in variants:
                    positional.append(value)
                continue
            unsupported = _INDETERMINATE in value.kinds or not value.sequences
            if unsupported and self._unknown_carrier_is_irrelevant(
                variants,
                required_fields,
                explicit_keyword_names,
                consumes_all_carriers,
            ):
                continue
            if unsupported:
                self._record_indeterminate(
                    argument, "sensitive call uses an unsupported *args carrier"
                )
            if not value.sequences:
                return None
            variants = self._expand_starred_argument(argument, value, variants)
            if variants is None:
                return None
        return variants

    def _bind_explicit_keyword(
        self,
        keyword: ast.keyword,
        value: _Value,
        variants: list[tuple[list[_Value], dict[str, _Value]]],
    ) -> bool:
        if keyword.arg is None:
            raise ValueError("explicit keyword argument must have a non-None name")
        if any(keyword.arg in keywords for _, keywords in variants):
            self._record_indeterminate(keyword, "sensitive call has an ambiguous duplicate keyword")
            return False
        for _, keywords in variants:
            keywords[keyword.arg] = value
        return True

    @staticmethod
    def _expanded_keyword_mapping(
        mapping: tuple[_MapEntry, ...],
        existing_keywords: dict[str, _Value],
    ) -> dict[str, _Value] | None:
        keywords = dict(existing_keywords)
        for entry in mapping:
            if _INDETERMINATE in entry.key.kinds or len(entry.key.strings) != 1:
                return None
            name = next(iter(entry.key.strings))
            if name in keywords:
                return None
            keywords[name] = entry.value
        return keywords

    def _expand_keyword_carrier(
        self,
        keyword: ast.keyword,
        value: _Value,
        variants: list[tuple[list[_Value], dict[str, _Value]]],
    ) -> list[tuple[list[_Value], dict[str, _Value]]] | None:
        expanded: list[tuple[list[_Value], dict[str, _Value]]] = []
        for positional, existing_keywords in variants:
            for mapping in value.mappings:
                keywords = self._expanded_keyword_mapping(mapping, existing_keywords)
                if keywords is None:
                    self._record_indeterminate(
                        keyword, "sensitive call has unsupported **kwargs keys"
                    )
                    return None
                expanded.append((list(positional), keywords))
                if len(expanded) > _MAX_ABSTRACT_ALTERNATIVES:
                    self._record_indeterminate(
                        keyword,
                        "sensitive call **kwargs expansion exceeded the alternative budget",
                    )
                    return None
        return expanded

    def _expand_keyword_arguments(
        self,
        node: ast.Call,
        values: dict[int, _Value],
        variants: list[tuple[list[_Value], dict[str, _Value]]],
        required_fields: set[tuple[int, str]],
        explicit_keyword_names: set[str],
        consumes_all_carriers: bool,
    ) -> list[tuple[list[_Value], dict[str, _Value]]] | None:
        for keyword in node.keywords:
            value = values.get(id(keyword.value), _UNKNOWN)
            if keyword.arg is not None:
                if not self._bind_explicit_keyword(keyword, value, variants):
                    return None
                continue
            unsupported = _INDETERMINATE in value.kinds or not value.mappings
            if unsupported and self._unknown_carrier_is_irrelevant(
                variants,
                required_fields,
                explicit_keyword_names,
                consumes_all_carriers,
            ):
                continue
            if unsupported:
                self._record_indeterminate(
                    keyword, "sensitive call uses an unsupported **kwargs carrier"
                )
            if not value.mappings:
                return None
            variants = self._expand_keyword_carrier(keyword, value, variants)
            if variants is None:
                return None
        return variants

    def _expand_sensitive_call(
        self,
        node: ast.Call,
        values: dict[int, _Value],
        function_kinds: frozenset[str],
    ) -> tuple[_ExpandedCall, ...]:
        required_fields = self._required_sensitive_fields(function_kinds)
        consumes_all_carriers = bool(
            function_kinds
            & {
                _DICT_SETDEFAULT,
                _DICT_UPDATE,
                _SYS_MODULES_UPDATE,
                _LAZY_EXPORTS_UPDATE,
            }
        )
        explicit_keyword_names = {
            keyword.arg for keyword in node.keywords if keyword.arg is not None
        }
        variants = self._expand_positional_arguments(
            node,
            values,
            required_fields,
            explicit_keyword_names,
            consumes_all_carriers,
        )
        if variants is None:
            return ()
        variants = self._expand_keyword_arguments(
            node,
            values,
            variants,
            required_fields,
            explicit_keyword_names,
            consumes_all_carriers,
        )
        if variants is None:
            return ()
        return tuple(
            _ExpandedCall(
                positional=tuple(positional),
                keywords=tuple(sorted(keywords.items(), key=lambda item: item[0].encode("utf-8"))),
            )
            for positional, keywords in variants
        )

    def _mapping_entries(self, value: _Value) -> tuple[_MapEntry, ...]:
        entries: list[_MapEntry] = []
        seen: set[tuple[tuple[_ValueInterner, int], tuple[_ValueInterner, int]]] = set()
        for mapping in value.mappings:
            for entry in mapping:
                key = (_value_token(entry.key), _value_token(entry.value))
                if key not in seen:
                    seen.add(key)
                    entries.append(entry)
        for sequence in value.sequences:
            for item in sequence:
                for pair in item.sequences:
                    if len(pair) == 2:
                        entry = _MapEntry(pair[0], pair[1])
                        key = (_value_token(entry.key), _value_token(entry.value))
                        if key not in seen:
                            seen.add(key)
                            entries.append(entry)
        return tuple(entries)

    def _check_mapping_keys(self, node: ast.AST, value: _Value, detail: str) -> None:
        self._require_determinate(node, value)
        for entry in self._mapping_entries(value):
            self._require_determinate(node, entry.key)
            self._append_targets(
                node,
                "FORBIDDEN_SYS_MODULES_ALIAS",
                entry.key.strings,
                detail,
            )

    def _check_mapping_values(self, node: ast.AST, value: _Value, detail: str) -> None:
        self._require_determinate(node, value)
        for entry in self._mapping_entries(value):
            self._require_determinate(node, entry.value)
            self._append_targets(
                node,
                "FORBIDDEN_LAZY_EXPORT_TARGET",
                entry.value.strings,
                detail,
            )

    @staticmethod
    def _mentions_deleted(value: _Value) -> bool:
        return any(_is_deleted_target(target) for target in value.strings)

    @staticmethod
    def _is_known_receiver(value: _Value) -> bool:
        return bool(
            value.kinds or value.strings or value.integers or value.sequences or value.mappings
        )

    @staticmethod
    def _sensitive_mapping_kinds(value: _Value) -> frozenset[str]:
        kinds: set[str] = set()
        pending = [value]
        seen: set[int] = set()
        while pending:
            current = pending.pop()
            identity = id(current)
            if identity in seen:
                continue
            seen.add(identity)
            kinds.update(current.kinds & {_SYS_MODULES, _LAZY_EXPORTS_KIND})
            for sequence in current.sequences:
                pending.extend(sequence)
            for mapping in current.mappings:
                for entry in mapping:
                    pending.extend((entry.key, entry.value))
        return frozenset(kinds)

    def _call_sensitive_mapping_kinds(
        self, node: ast.Call, values: dict[int, _Value]
    ) -> frozenset[str]:
        kinds: set[str] = set()
        for argument in node.args:
            kinds.update(self._sensitive_mapping_kinds(values.get(id(argument), _UNKNOWN)))
        for keyword in node.keywords:
            kinds.update(self._sensitive_mapping_kinds(values.get(id(keyword.value), _UNKNOWN)))
        return frozenset(kinds)

    def _check_direct_setitem(
        self,
        node: ast.AST,
        receiver: _Value,
        key: _Value,
        value: _Value,
    ) -> None:
        if _INDETERMINATE in receiver.kinds:
            self._record_indeterminate(node, "dict.__setitem__ receiver is analysis-indeterminate")
            return
        if _SYS_MODULES in receiver.kinds:
            self._require_determinate(node, key)
            self._append_targets(
                node,
                "FORBIDDEN_SYS_MODULES_ALIAS",
                key.strings,
                "dict.__setitem__ targets the deleted sys.modules namespace",
            )
            return
        if _LAZY_EXPORTS_KIND in receiver.kinds:
            self._require_determinate(node, value)
            self._append_targets(
                node,
                "FORBIDDEN_LAZY_EXPORT_TARGET",
                value.strings,
                "dict.__setitem__ targets the deleted lazy export namespace",
            )
            return
        if not self._is_known_receiver(receiver) and (
            self._mentions_deleted(key) or self._mentions_deleted(value)
        ):
            self._record_indeterminate(
                node,
                "dict.__setitem__ could target a protected mapping receiver",
            )

    def _check_direct_ior(
        self,
        node: ast.AST,
        receiver: _Value,
        updates: _Value,
    ) -> None:
        if _INDETERMINATE in receiver.kinds:
            self._record_indeterminate(node, "dict.__ior__ receiver is analysis-indeterminate")
            return
        if _SYS_MODULES in receiver.kinds:
            self._check_mapping_keys(
                node,
                updates,
                "dict.__ior__ targets the deleted sys.modules namespace",
            )
            return
        if _LAZY_EXPORTS_KIND in receiver.kinds:
            self._check_mapping_values(
                node,
                updates,
                "dict.__ior__ targets the deleted lazy export namespace",
            )
            return
        entries = self._mapping_entries(updates)
        if not self._is_known_receiver(receiver) and any(
            self._mentions_deleted(entry.key) or self._mentions_deleted(entry.value)
            for entry in entries
        ):
            self._record_indeterminate(
                node,
                "dict.__ior__ could target a protected mapping receiver",
            )

    def _check_direct_update(
        self,
        node: ast.AST,
        receiver: _Value,
        updates: tuple[_Value, ...],
        keywords: tuple[tuple[str, _Value], ...],
    ) -> None:
        if _INDETERMINATE in receiver.kinds:
            self._record_indeterminate(node, "dict.update receiver is analysis-indeterminate")
            return
        if _SYS_MODULES in receiver.kinds:
            for update in updates:
                self._check_mapping_keys(
                    node,
                    update,
                    "dict.update targets the deleted sys.modules namespace",
                )
            for name, _ in keywords:
                self._append_targets(
                    node,
                    "FORBIDDEN_SYS_MODULES_ALIAS",
                    {name},
                    "dict.update targets the deleted sys.modules namespace",
                )
            return
        if _LAZY_EXPORTS_KIND in receiver.kinds:
            for update in updates:
                self._check_mapping_values(
                    node,
                    update,
                    "dict.update targets the deleted lazy export namespace",
                )
            for _, value in keywords:
                self._require_determinate(node, value)
                self._append_targets(
                    node,
                    "FORBIDDEN_LAZY_EXPORT_TARGET",
                    value.strings,
                    "dict.update targets the deleted lazy export namespace",
                )
            return
        entries = [entry for update in updates for entry in self._mapping_entries(update)]
        relevant = any(
            self._mentions_deleted(entry.key) or self._mentions_deleted(entry.value)
            for entry in entries
        ) or any(
            _is_deleted_target(name) or self._mentions_deleted(value) for name, value in keywords
        )
        if not self._is_known_receiver(receiver) and relevant:
            self._record_indeterminate(
                node, "dict.update could target a protected mapping receiver"
            )

    def _check_direct_setdefault(
        self,
        node: ast.AST,
        receiver: _Value,
        key: _Value,
        value: _Value,
    ) -> None:
        if _INDETERMINATE in receiver.kinds:
            self._record_indeterminate(node, "dict.setdefault receiver is analysis-indeterminate")
            return
        if _SYS_MODULES in receiver.kinds:
            self._require_determinate(node, key)
            self._append_targets(
                node,
                "FORBIDDEN_SYS_MODULES_ALIAS",
                key.strings,
                "dict.setdefault targets the deleted sys.modules namespace",
            )
            return
        if _LAZY_EXPORTS_KIND in receiver.kinds:
            self._require_determinate(node, value)
            self._append_targets(
                node,
                "FORBIDDEN_LAZY_EXPORT_TARGET",
                value.strings,
                "dict.setdefault targets the deleted lazy export namespace",
            )
            return
        if not self._is_known_receiver(receiver) and (
            self._mentions_deleted(key) or self._mentions_deleted(value)
        ):
            self._record_indeterminate(
                node,
                "dict.setdefault could target a protected mapping receiver",
            )

    def _keyword_value(
        self,
        node: ast.Call,
        values: dict[int, _Value],
        name: str,
    ) -> _Value:
        for keyword in node.keywords:
            if keyword.arg == name:
                return values.get(id(keyword.value), _UNKNOWN)
        return _UNKNOWN

    def _call_argument(
        self,
        node: ast.Call,
        values: dict[int, _Value],
        position: int,
        keyword: str,
    ) -> _Value:
        if len(node.args) > position:
            return values.get(id(node.args[position]), _UNKNOWN)
        return self._keyword_value(node, values, keyword)

    def _combine_strings(
        self,
        node: ast.AST,
        left: _Value,
        right: _Value,
    ) -> _Value:
        if _INDETERMINATE in left.kinds or _INDETERMINATE in right.kinds:
            return _Value(kinds=frozenset({_INDETERMINATE}))
        if not left.strings or not right.strings:
            return _UNKNOWN
        if len(left.strings) * len(right.strings) > _MAX_ABSTRACT_ALTERNATIVES:
            return _Value(kinds=frozenset({_INDETERMINATE}))
        result: set[str] = set()
        for prefix in sorted(left.strings, key=lambda value: value.encode("utf-8")):
            for suffix in sorted(right.strings, key=lambda value: value.encode("utf-8")):
                self.budget.spend(node)
                if len(prefix) + len(suffix) <= _MAX_ABSTRACT_TEXT:
                    result.add(prefix + suffix)
        if len(result) > _MAX_ABSTRACT_ALTERNATIVES:
            return _Value(kinds=frozenset({_INDETERMINATE}))
        return _Value(strings=frozenset(result))

    def _dict_value(self, node: ast.Call, values: dict[int, _Value]) -> _Value:
        entries: list[_MapEntry] = []
        for argument in node.args:
            entries.extend(self._mapping_entries(values.get(id(argument), _UNKNOWN)))
        for keyword in node.keywords:
            value = values.get(id(keyword.value), _UNKNOWN)
            if keyword.arg is None:
                entries.extend(self._mapping_entries(value))
            else:
                entries.append(_MapEntry(_Value(strings=frozenset({keyword.arg})), value))
        return _Value(mappings=(tuple(entries),))
