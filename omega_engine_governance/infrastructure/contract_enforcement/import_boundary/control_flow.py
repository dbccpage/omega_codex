"""Control-flow and lexical-scope fixed-point analysis."""

from __future__ import annotations

import ast
from collections import deque

from .abstract_values import (
    _UNKNOWN,
    _AnalysisLimit,
    _base_environment,
    _bound_import_value,
    _merge_values,
    _parameter_names,
    _scope_body,
    _Value,
    _value_token,
    _value_with_kind,
    _ValueInterner,
)
from .policy import (
    _INDETERMINATE,
    _LAZY_EXPORTS_KIND,
    _MAX_ABSTRACT_ALTERNATIVES,
    _MAX_SCOPES,
    _SYS_MODULES,
)
from .reports import ImportBoundaryViolation, _from_import_module, _is_deleted_target

_MATCH_BIND_HANDLER_NAMES = {
    ast.MatchAs: "_bind_match_as",
    ast.MatchClass: "_bind_match_class",
    ast.MatchMapping: "_bind_match_mapping",
    ast.MatchOr: "_bind_match_or",
    ast.MatchSequence: "_bind_match_sequence",
    ast.MatchStar: "_bind_match_star",
}
_CONNECT_HANDLER_NAMES = {
    ast.AsyncFor: "_connect_loop",
    ast.AsyncWith: "_connect_with",
    ast.For: "_connect_loop",
    ast.If: "_connect_if",
    ast.Match: "_connect_match",
    ast.Try: "_connect_try",
    ast.TryStar: "_connect_try",
    ast.While: "_connect_loop",
    ast.With: "_connect_with",
}
_STATEMENT_HANDLER_NAMES = (
    ((ast.Import, ast.ImportFrom), "_process_import_statement"),
    ((ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef), "_process_definition_statement"),
    ((ast.Assign,), "_process_assignment"),
    ((ast.AnnAssign,), "_process_annotated_assignment"),
    ((ast.AugAssign,), "_process_augmented_assignment"),
    ((ast.Expr,), "_process_expression_statement"),
    ((ast.For, ast.AsyncFor), "_process_for_statement"),
    ((ast.With, ast.AsyncWith), "_process_with_statement"),
    ((ast.Delete,), "_process_delete_statement"),
    ((ast.If, ast.While), "_process_test_statement"),
    ((ast.Return, ast.Yield, ast.YieldFrom), "_process_return_statement"),
    ((ast.Raise,), "_process_raise_statement"),
    ((ast.Assert,), "_process_assert_statement"),
    ((ast.Match,), "_process_match_statement"),
    ((ast.Try, ast.TryStar), "_process_try_statement"),
)


class ControlFlowAnalysis:
    @staticmethod
    def _pattern_capture_names(pattern: ast.pattern) -> frozenset[str]:
        names: set[str] = set()
        pending: list[ast.AST] = [pattern]
        while pending:
            current = pending.pop()
            if isinstance(current, ast.MatchAs) and current.name is not None:
                names.add(current.name)
            elif isinstance(current, ast.MatchStar) and current.name is not None:
                names.add(current.name)
            elif isinstance(current, ast.MatchMapping) and current.rest is not None:
                names.add(current.rest)
            pending.extend(ast.iter_child_nodes(current))
        return frozenset(names)

    def _bind_match_pattern(
        self,
        pattern: ast.pattern,
        subject: _Value,
        environment: dict[str, _Value],
    ) -> None:
        pending: list[tuple[ast.pattern, _Value]] = [(pattern, subject)]
        while pending:
            current, current_value = pending.pop()
            self.budget.spend(current)
            handler_name = _MATCH_BIND_HANDLER_NAMES.get(type(current))
            if handler_name is not None:
                handler = getattr(self, handler_name)
                handler(current, current_value, environment, pending)

    @staticmethod
    def _bind_match_as(
        pattern: ast.pattern,
        value: _Value,
        environment: dict[str, _Value],
        pending: list[tuple[ast.pattern, _Value]],
    ) -> None:
        if not isinstance(pattern, ast.MatchAs):
            return
        if pattern.name is not None:
            environment[pattern.name] = value
        if pattern.pattern is not None:
            pending.append((pattern.pattern, value))

    @staticmethod
    def _bind_match_star(
        pattern: ast.pattern,
        value: _Value,
        environment: dict[str, _Value],
        pending: list[tuple[ast.pattern, _Value]],
    ) -> None:
        del pending
        if isinstance(pattern, ast.MatchStar) and pattern.name is not None:
            environment[pattern.name] = value

    def _match_sequence_child_value(
        self,
        pattern: ast.MatchSequence,
        value: _Value,
        index: int,
        child: ast.pattern,
    ) -> _Value:
        candidates: list[_Value] = []
        for sequence in value.sequences:
            if isinstance(child, ast.MatchStar):
                remaining = len(pattern.patterns) - index - 1
                stop = len(sequence) - remaining if remaining else len(sequence)
                if stop >= index:
                    candidates.append(_Value(sequences=(sequence[index:stop],)))
            elif index < len(sequence):
                candidates.append(sequence[index])
        return _merge_values(candidates, budget=self.budget, node=child) if candidates else _UNKNOWN

    def _bind_match_sequence(
        self,
        pattern: ast.pattern,
        value: _Value,
        environment: dict[str, _Value],
        pending: list[tuple[ast.pattern, _Value]],
    ) -> None:
        del environment
        if not isinstance(pattern, ast.MatchSequence):
            return
        for index, child in enumerate(pattern.patterns):
            pending.append((child, self._match_sequence_child_value(pattern, value, index, child)))

    @staticmethod
    def _literal_pattern_value(node: ast.expr) -> _Value:
        if not isinstance(node, ast.Constant):
            return _UNKNOWN
        if isinstance(node.value, str):
            return _Value(strings=frozenset({node.value}))
        if isinstance(node.value, int):
            return _Value(integers=frozenset({node.value}))
        return _UNKNOWN

    def _mapping_pattern_child_value(
        self, node: ast.expr, child: ast.pattern, value: _Value
    ) -> _Value:
        key = self._literal_pattern_value(node)
        candidates = [
            entry.value
            for mapping in value.mappings
            for entry in mapping
            if entry.key.strings & key.strings or entry.key.integers & key.integers
        ]
        return _merge_values(candidates, budget=self.budget, node=child) if candidates else _UNKNOWN

    def _bind_match_mapping(
        self,
        pattern: ast.pattern,
        value: _Value,
        environment: dict[str, _Value],
        pending: list[tuple[ast.pattern, _Value]],
    ) -> None:
        if not isinstance(pattern, ast.MatchMapping):
            return
        if pattern.rest is not None:
            environment[pattern.rest] = value
        for key, child in zip(pattern.keys, pattern.patterns, strict=True):
            pending.append((child, self._mapping_pattern_child_value(key, child, value)))

    @staticmethod
    def _bind_match_class(
        pattern: ast.pattern,
        value: _Value,
        environment: dict[str, _Value],
        pending: list[tuple[ast.pattern, _Value]],
    ) -> None:
        del value, environment
        if isinstance(pattern, ast.MatchClass):
            pending.extend(
                (child, _UNKNOWN) for child in (*pattern.patterns, *pattern.kwd_patterns)
            )

    def _bind_match_or(
        self,
        pattern: ast.pattern,
        value: _Value,
        environment: dict[str, _Value],
        pending: list[tuple[ast.pattern, _Value]],
    ) -> None:
        del pending
        if not isinstance(pattern, ast.MatchOr):
            return
        for name in self._pattern_capture_names(pattern):
            environment[name] = value

    @staticmethod
    def _pattern_is_irrefutable(pattern: ast.pattern) -> bool:
        return isinstance(pattern, ast.MatchAs) and pattern.pattern is None

    @staticmethod
    def _connect_if(
        statement: ast.stmt,
        next_node: ast.stmt | None,
        loop_head: ast.stmt | None,
        break_target: ast.stmt | None,
        successors: dict[ast.stmt, tuple[ast.stmt | None, ...]],
        tasks: list[tuple[tuple[ast.stmt, ...], ast.stmt | None, ast.stmt | None, ast.stmt | None]],
    ) -> None:
        if not isinstance(statement, ast.If):
            return
        body_entry = statement.body[0] if statement.body else next_node
        else_entry = statement.orelse[0] if statement.orelse else next_node
        successors[statement] = (body_entry, else_entry)
        tasks.append((tuple(statement.body), next_node, loop_head, break_target))
        tasks.append((tuple(statement.orelse), next_node, loop_head, break_target))

    @staticmethod
    def _connect_loop(
        statement: ast.stmt,
        next_node: ast.stmt | None,
        loop_head: ast.stmt | None,
        break_target: ast.stmt | None,
        successors: dict[ast.stmt, tuple[ast.stmt | None, ...]],
        tasks: list[tuple[tuple[ast.stmt, ...], ast.stmt | None, ast.stmt | None, ast.stmt | None]],
    ) -> None:
        if not isinstance(statement, (ast.For, ast.AsyncFor, ast.While)):
            return
        after_loop = statement.orelse[0] if statement.orelse else next_node
        body_entry = statement.body[0] if statement.body else statement
        successors[statement] = (body_entry, after_loop)
        tasks.append((tuple(statement.body), statement, statement, after_loop))
        tasks.append((tuple(statement.orelse), next_node, loop_head, break_target))

    @staticmethod
    def _connect_with(
        statement: ast.stmt,
        next_node: ast.stmt | None,
        loop_head: ast.stmt | None,
        break_target: ast.stmt | None,
        successors: dict[ast.stmt, tuple[ast.stmt | None, ...]],
        tasks: list[tuple[tuple[ast.stmt, ...], ast.stmt | None, ast.stmt | None, ast.stmt | None]],
    ) -> None:
        if not isinstance(statement, (ast.With, ast.AsyncWith)):
            return
        body_entry = statement.body[0] if statement.body else next_node
        successors[statement] = (body_entry,)
        tasks.append((tuple(statement.body), next_node, loop_head, break_target))

    @staticmethod
    def _connect_try(
        statement: ast.stmt,
        next_node: ast.stmt | None,
        loop_head: ast.stmt | None,
        break_target: ast.stmt | None,
        successors: dict[ast.stmt, tuple[ast.stmt | None, ...]],
        tasks: list[tuple[tuple[ast.stmt, ...], ast.stmt | None, ast.stmt | None, ast.stmt | None]],
    ) -> None:
        if not isinstance(statement, (ast.Try, ast.TryStar)):
            return
        final_entry = statement.finalbody[0] if statement.finalbody else next_node
        else_entry = statement.orelse[0] if statement.orelse else final_entry
        branches = [statement.body[0] if statement.body else else_entry]
        branches.extend(
            handler.body[0] if handler.body else final_entry for handler in statement.handlers
        )
        branches.append(final_entry)
        successors[statement] = tuple(branches)
        tasks.append((tuple(statement.finalbody), next_node, loop_head, break_target))
        tasks.append((tuple(statement.orelse), final_entry, loop_head, break_target))
        tasks.append((tuple(statement.body), else_entry, loop_head, break_target))
        tasks.extend(
            (tuple(handler.body), final_entry, loop_head, break_target)
            for handler in statement.handlers
        )

    def _connect_match(
        self,
        statement: ast.stmt,
        next_node: ast.stmt | None,
        loop_head: ast.stmt | None,
        break_target: ast.stmt | None,
        successors: dict[ast.stmt, tuple[ast.stmt | None, ...]],
        tasks: list[tuple[tuple[ast.stmt, ...], ast.stmt | None, ast.stmt | None, ast.stmt | None]],
    ) -> None:
        if not isinstance(statement, ast.Match):
            return
        branches = [case.body[0] if case.body else next_node for case in statement.cases]
        if not any(self._pattern_is_irrefutable(case.pattern) for case in statement.cases):
            branches.append(next_node)
        successors[statement] = tuple(branches)
        tasks.extend(
            (tuple(case.body), next_node, loop_head, break_target) for case in statement.cases
        )

    def _connect_statement(
        self,
        statement: ast.stmt,
        next_node: ast.stmt | None,
        loop_head: ast.stmt | None,
        break_target: ast.stmt | None,
        successors: dict[ast.stmt, tuple[ast.stmt | None, ...]],
        tasks: list[tuple[tuple[ast.stmt, ...], ast.stmt | None, ast.stmt | None, ast.stmt | None]],
    ) -> None:
        handler_name = _CONNECT_HANDLER_NAMES.get(type(statement))
        if handler_name is not None:
            handler = getattr(self, handler_name)
            handler(statement, next_node, loop_head, break_target, successors, tasks)
            return
        if isinstance(statement, ast.Break):
            successors[statement] = (break_target or next_node,)
        elif isinstance(statement, ast.Continue):
            successors[statement] = (loop_head or next_node,)
        elif isinstance(statement, (ast.Return, ast.Raise)):
            successors[statement] = (None,)
        else:
            successors[statement] = (next_node,)

    @staticmethod
    def _back_edges(
        successors: dict[ast.stmt, tuple[ast.stmt | None, ...]],
    ) -> frozenset[tuple[ast.stmt, ast.stmt]]:
        back_edges: set[tuple[ast.stmt, ast.stmt]] = set()
        loops = (
            statement
            for statement in successors
            if isinstance(statement, (ast.For, ast.AsyncFor, ast.While))
        )
        for loop in loops:
            body_nodes = {
                descendant
                for statement in loop.body
                for descendant in ast.walk(statement)
                if isinstance(descendant, ast.stmt) and descendant in successors
            }
            back_edges.update((source, loop) for source in body_nodes if loop in successors[source])
        return frozenset(back_edges)

    def _flow_graph(
        self, scope: ast.AST
    ) -> tuple[
        ast.stmt | None,
        dict[ast.stmt, tuple[ast.stmt | None, ...]],
        frozenset[tuple[ast.stmt, ast.stmt]],
    ]:
        """Build a bounded lexical CFG without descending into child scopes."""

        body = tuple(node for node in _scope_body(scope) if isinstance(node, ast.stmt))
        entry = body[0] if body else None
        successors: dict[ast.stmt, tuple[ast.stmt | None, ...]] = {}
        tasks = [(body, None, None, None)]
        while tasks:
            block, continuation, loop_head, break_target = tasks.pop()
            next_node = continuation
            for statement in reversed(block):
                self.budget.spend(statement)
                self._connect_statement(
                    statement,
                    next_node,
                    loop_head,
                    break_target,
                    successors,
                    tasks,
                )
                next_node = statement
        return entry, successors, self._back_edges(successors)

    def _join_environments(
        self,
        current: dict[str, _Value],
        incoming: dict[str, _Value],
        node: ast.AST,
    ) -> dict[str, _Value]:
        joined: dict[str, _Value] = {}
        for name in sorted(
            current.keys() | incoming.keys(), key=lambda value: value.encode("utf-8")
        ):
            current_value = current.get(name, _UNKNOWN)
            incoming_value = incoming.get(name, _UNKNOWN)
            joined[name] = (
                current_value
                if current_value == incoming_value
                else _merge_values(
                    (current_value, incoming_value),
                    budget=self.budget,
                    node=node,
                )
            )
        return joined

    def _widen_value(
        self,
        current: _Value,
        incoming: _Value,
        node: ast.AST,
    ) -> _Value:
        if current == incoming:
            return current
        if current.sequences == incoming.sequences and current.mappings == incoming.mappings:
            return _merge_values((current, incoming), budget=self.budget, node=node)

        kinds = {*current.kinds, *incoming.kinds, _INDETERMINATE}
        strings = {*current.strings, *incoming.strings}
        integers = {*current.integers, *incoming.integers}
        sensitive_leaves = self._sensitive_widening_leaves(current, incoming, node)
        if len(strings) > _MAX_ABSTRACT_ALTERNATIVES:
            strings = {target for target in strings if _is_deleted_target(target)}
        if len(integers) > _MAX_ABSTRACT_ALTERNATIVES:
            integers.clear()
        return _Value(
            kinds=frozenset(kinds),
            strings=frozenset(strings),
            integers=frozenset(integers),
            sequences=(tuple(sensitive_leaves),) if sensitive_leaves else (),
        )

    def _sensitive_widening_leaves(
        self, current: _Value, incoming: _Value, node: ast.AST
    ) -> list[_Value]:
        pending = [
            item
            for value in (current, incoming)
            for sequence in value.sequences
            for item in sequence
        ]
        pending.extend(
            item
            for value in (current, incoming)
            for mapping in value.mappings
            for entry in mapping
            for item in (entry.key, entry.value)
        )
        seen: set[tuple[_ValueInterner, int]] = set()
        sensitive_leaves: list[_Value] = []
        while pending:
            value = pending.pop()
            token = _value_token(value)
            if token in seen:
                continue
            seen.add(token)
            self.budget.spend(node)
            if value.kinds - {_INDETERMINATE} or any(
                _is_deleted_target(target) for target in value.strings
            ):
                sensitive_leaves.append(value)
            for sequence in value.sequences:
                pending.extend(sequence)
            for mapping in value.mappings:
                for entry in mapping:
                    pending.extend((entry.key, entry.value))
        return sensitive_leaves

    def _widen_environments(
        self,
        current: dict[str, _Value],
        incoming: dict[str, _Value],
        node: ast.AST,
    ) -> dict[str, _Value]:
        return {
            name: self._widen_value(
                current.get(name, _UNKNOWN),
                incoming.get(name, _UNKNOWN),
                node,
            )
            for name in sorted(
                current.keys() | incoming.keys(),
                key=lambda value: value.encode("utf-8"),
            )
        }

    def _check_assignment_target(
        self,
        target: ast.AST,
        value: _Value,
        environment: dict[str, _Value],
        children: list[ast.AST],
    ) -> None:
        if isinstance(target, ast.Name) and target.id.endswith("_EXPORTS"):
            self._check_mapping_values(
                target,
                value,
                "lazy export construction targets the deleted contract namespace",
            )
            return
        if isinstance(target, ast.Subscript):
            base = self._eval_expression(target.value, environment, children)
            index = self._eval_expression(target.slice, environment, children)
            if _SYS_MODULES in base.kinds:
                self._require_determinate(target, index)
                self._append_targets(
                    target,
                    "FORBIDDEN_SYS_MODULES_ALIAS",
                    index.strings,
                    "sys.modules references the deleted contract namespace",
                )
            if _LAZY_EXPORTS_KIND in base.kinds:
                self._require_determinate(target, value)
                self._append_targets(
                    target,
                    "FORBIDDEN_LAZY_EXPORT_TARGET",
                    value.strings,
                    "lazy export subscript mutation targets the deleted contract namespace",
                )

    def _process_import(
        self, node: ast.Import | ast.ImportFrom, environment: dict[str, _Value]
    ) -> None:
        if isinstance(node, ast.Import):
            for alias in node.names:
                self._append_targets(
                    node,
                    "FORBIDDEN_IMPORT",
                    {alias.name},
                    "direct import targets the deleted contract namespace",
                )
                bound = alias.asname or alias.name.split(".", maxsplit=1)[0]
                module = alias.name if alias.asname else alias.name.split(".", 1)[0]
                environment[bound] = _bound_import_value(module)
            return
        module = _from_import_module(node, self.path)
        if module:
            # A parent-package import of a retired member is also a dependency:
            # `from ...contract_core import schema` must not bypass the guard.
            targets = (
                {module}
                if _is_deleted_target(module)
                else {f"{module}.{alias.name}" for alias in node.names}
            )
            self._append_targets(
                node,
                "FORBIDDEN_FROM_IMPORT",
                targets,
                "from-import targets the deleted contract namespace",
            )
        for alias in node.names:
            bound = alias.asname or alias.name
            environment[bound] = _bound_import_value(module, alias.name)

    def _process_assignment(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if not isinstance(node, ast.Assign):
            return
        value = self._eval_expression(node.value, environment, children)
        for target in node.targets:
            self._check_assignment_target(target, value, environment, children)
            bound_value = value
            if isinstance(target, ast.Name) and target.id.endswith("_EXPORTS"):
                bound_value = _value_with_kind(value, _LAZY_EXPORTS_KIND)
            self._bind_target(target, bound_value, environment)

    def _process_annotated_assignment(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if not isinstance(node, ast.AnnAssign):
            return
        self._eval_expression(node.annotation, environment, children)
        value = (
            self._eval_expression(node.value, environment, children)
            if node.value is not None
            else _UNKNOWN
        )
        self._check_assignment_target(node.target, value, environment, children)
        if node.value is None:
            return
        bound_value = value
        if isinstance(node.target, ast.Name) and node.target.id.endswith("_EXPORTS"):
            bound_value = _value_with_kind(value, _LAZY_EXPORTS_KIND)
        self._bind_target(node.target, bound_value, environment)

    def _process_augmented_assignment(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if not isinstance(node, ast.AugAssign):
            return
        target = self._eval_expression(node.target, environment, children)
        value = self._eval_expression(node.value, environment, children)
        if _SYS_MODULES in target.kinds:
            self._check_mapping_keys(
                node,
                value,
                "sys.modules augmented update targets the deleted contract namespace",
            )
        if _LAZY_EXPORTS_KIND in target.kinds:
            self._check_mapping_values(
                node,
                value,
                "lazy export augmented update targets the deleted contract namespace",
            )
        if isinstance(node.target, ast.Name):
            environment[node.target.id] = _merge_values(
                (target, value), budget=self.budget, node=node
            )

    def _process_expression_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if isinstance(node, ast.Expr):
            self._eval_expression(node.value, environment, children)

    def _process_for_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if not isinstance(node, (ast.For, ast.AsyncFor)):
            return
        iterable = self._eval_expression(node.iter, environment, children)
        self._bind_target(node.target, self._iter_element(node.iter, iterable), environment)

    def _process_with_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if not isinstance(node, (ast.With, ast.AsyncWith)):
            return
        for item in node.items:
            self._eval_expression(item.context_expr, environment, children)
            if item.optional_vars is not None:
                self._bind_target(item.optional_vars, _UNKNOWN, environment)

    def _process_delete_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if not isinstance(node, ast.Delete):
            return
        for target in node.targets:
            if isinstance(target, ast.Name):
                environment[target.id] = _UNKNOWN
            else:
                self._eval_expression(target, environment, children)

    def _process_test_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if isinstance(node, (ast.If, ast.While)):
            self._eval_expression(node.test, environment, children)

    def _process_return_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        value = getattr(node, "value", None)
        if value is not None:
            self._eval_expression(value, environment, children)

    def _process_raise_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if not isinstance(node, ast.Raise):
            return
        if node.exc is not None:
            self._eval_expression(node.exc, environment, children)
        if node.cause is not None:
            self._eval_expression(node.cause, environment, children)

    def _process_assert_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if not isinstance(node, ast.Assert):
            return
        self._eval_expression(node.test, environment, children)
        if node.msg is not None:
            self._eval_expression(node.msg, environment, children)

    def _process_match_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if not isinstance(node, ast.Match):
            return
        self._eval_expression(node.subject, environment, children)
        for case in node.cases:
            if case.guard is not None:
                self._eval_expression(case.guard, environment, children)

    def _process_try_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if not isinstance(node, (ast.Try, ast.TryStar)):
            return
        for handler in node.handlers:
            if handler.type is not None:
                self._eval_expression(handler.type, environment, children)

    def _process_type_alias(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        self._eval_expression(node.value, environment, children)
        self._bind_target(node.name, _UNKNOWN, environment)

    def _process_import_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        del children
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            self._process_import(node, environment)

    def _process_definition_statement(
        self, node: ast.stmt, environment: dict[str, _Value], children: list[ast.AST]
    ) -> None:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            self._scan_definition(node, environment, children)

    def _process_statement(
        self,
        node: ast.stmt,
        environment: dict[str, _Value],
        children: list[ast.AST],
    ) -> None:
        self.budget.spend(node)
        for node_types, handler_name in _STATEMENT_HANDLER_NAMES:
            if isinstance(node, node_types):
                handler = getattr(self, handler_name)
                handler(node, environment, children)
                return
        type_alias = getattr(ast, "TypeAlias", ())
        if type_alias and isinstance(node, type_alias):
            self._process_type_alias(node, environment, children)

    def _initial_scope_environment(
        self, scope: ast.AST, inherited: dict[str, _Value]
    ) -> dict[str, _Value]:
        self._class_lexical_parent = dict(inherited) if isinstance(scope, ast.ClassDef) else None
        environment = dict(inherited)
        if isinstance(scope, ast.Module):
            return environment
        local, _, _ = self._scope_declarations(scope)
        environment.update({name: _UNKNOWN for name in local})
        arguments = getattr(scope, "args", None)
        if isinstance(arguments, ast.arguments):
            environment.update({name: _UNKNOWN for name in _parameter_names(arguments)})
        return environment

    def _match_outputs(
        self,
        statement: ast.Match,
        current: dict[str, _Value],
        destinations: tuple[ast.stmt | None, ...],
        children: list[ast.AST],
    ) -> list[dict[str, _Value]]:
        subject = self._eval_expression(statement.subject, current, children)
        outputs: list[dict[str, _Value]] = []
        for case in statement.cases:
            branch = dict(current)
            self._bind_match_pattern(case.pattern, subject, branch)
            if case.guard is not None:
                self._eval_expression(case.guard, branch, children)
            outputs.append(branch)
        if len(destinations) > len(statement.cases):
            outputs.append(current)
        return outputs

    def _scope_outputs(
        self,
        statement: ast.stmt,
        current: dict[str, _Value],
        destinations: tuple[ast.stmt | None, ...],
        children: list[ast.AST],
    ) -> list[dict[str, _Value]]:
        if isinstance(statement, (ast.For, ast.AsyncFor)):
            iterable = self._eval_expression(statement.iter, current, children)
            body_environment = dict(current)
            self._bind_target(
                statement.target,
                self._iter_element(statement.iter, iterable),
                body_environment,
            )
            return [body_environment, current]
        if isinstance(statement, (ast.While, ast.If)):
            self._eval_expression(statement.test, current, children)
            return [dict(current), current]
        if isinstance(statement, ast.Match):
            return self._match_outputs(statement, current, destinations, children)
        self._process_statement(statement, current, children)
        return [dict(current) for _ in destinations]

    def _merge_destination(
        self,
        statement: ast.stmt,
        destination: ast.stmt | None,
        output: dict[str, _Value],
        incoming: dict[ast.stmt, dict[str, _Value]],
        pending: deque[ast.stmt],
        back_edges: frozenset[tuple[ast.stmt, ast.stmt]],
        final_environment: dict[str, _Value] | None,
    ) -> dict[str, _Value] | None:
        if destination is None:
            return (
                output
                if final_environment is None
                else self._join_environments(final_environment, output, statement)
            )
        previous = incoming.get(destination)
        if previous is None:
            incoming[destination] = output
            pending.append(destination)
            return final_environment
        joined = self._join_environments(previous, output, destination)
        if (statement, destination) in back_edges and joined != previous:
            joined = self._widen_environments(previous, joined, destination)
        if joined != previous:
            incoming[destination] = joined
            pending.append(destination)
        return final_environment

    def _analyze_scope(
        self, scope: ast.AST, inherited: dict[str, _Value]
    ) -> tuple[dict[str, _Value], list[ast.AST]]:
        environment = self._initial_scope_environment(scope, inherited)
        children: list[ast.AST] = []
        if isinstance(scope, ast.Lambda):
            self._eval_expression(scope.body, environment, children)
            return environment, children
        entry, successors, back_edges = self._flow_graph(scope)
        if entry is None:
            return environment, children
        incoming: dict[ast.stmt, dict[str, _Value]] = {entry: environment}
        pending: deque[ast.stmt] = deque([entry])
        final_environment: dict[str, _Value] | None = None
        while pending:
            statement = pending.popleft()
            current = dict(incoming[statement])
            destinations = successors[statement]
            outputs = self._scope_outputs(statement, current, destinations, children)
            for destination, output in zip(destinations, outputs, strict=True):
                final_environment = self._merge_destination(
                    statement,
                    destination,
                    output,
                    incoming,
                    pending,
                    back_edges,
                    final_environment,
                )
        return final_environment or environment, children

    def run(self, tree: ast.Module) -> list[ImportBoundaryViolation]:
        scopes: deque[tuple[ast.AST, dict[str, _Value]]] = deque([(tree, _base_environment())])
        analyzed = 0
        while scopes:
            scope, inherited = scopes.popleft()
            analyzed += 1
            if analyzed > _MAX_SCOPES:
                raise _AnalysisLimit(scope, "lexical-scope budget exceeded")
            final_environment, children = self._analyze_scope(scope, inherited)
            child_environment = inherited if isinstance(scope, ast.ClassDef) else final_environment
            for child in children:
                scopes.append((child, dict(child_environment)))
        return self.violations
