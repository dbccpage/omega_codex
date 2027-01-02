"""Expression and lexical-scope analysis for the import boundary."""

from __future__ import annotations

import ast

from .abstract_values import (
    _UNKNOWN,
    _attribute_kinds,
    _expression_children,
    _MapEntry,
    _merge_values,
    _scope_body,
    _Value,
)
from .policy import (
    _COMPREHENSION_NODES,
    _DICT_FUNCTION,
    _DICT_IOR,
    _DICT_SETDEFAULT,
    _DICT_SETITEM,
    _DICT_UPDATE,
    _DYNAMIC_IMPORT,
    _GETATTR_FUNCTION,
    _INDETERMINATE,
    _LAZY_EXPORTS_KEY_CALL,
    _LAZY_EXPORTS_UPDATE,
    _MAPPING_KEY_DELETE,
    _MAPPING_READ_ONLY,
    _MAPPING_UNSUPPORTED,
    _MAX_ABSTRACT_ALTERNATIVES,
    _READ_ONLY_FUNCTION,
    _SYS_MODULES,
    _SYS_MODULES_KEY_CALL,
    _SYS_MODULES_UPDATE,
)

_EXPRESSION_HANDLER_NAMES = {
    ast.Attribute: "_attribute_expression",
    ast.Call: "_call_expression",
    ast.Constant: "_constant_expression",
    ast.Dict: "_dict_expression",
    ast.FormattedValue: "_formatted_expression",
    ast.JoinedStr: "_joined_string_expression",
    ast.Name: "_name_expression",
    ast.NamedExpr: "_named_expression",
    ast.Set: "_set_expression",
    ast.Starred: "_starred_expression",
    ast.Subscript: "_subscript_expression",
}
_CALL_HANDLER_NAMES = {
    _DYNAMIC_IMPORT: "_check_dynamic_import_variant",
    _SYS_MODULES_KEY_CALL: "_check_sys_modules_key_variant",
    _SYS_MODULES_UPDATE: "_check_sys_modules_update_variant",
    _LAZY_EXPORTS_KEY_CALL: "_check_lazy_key_variant",
    _LAZY_EXPORTS_UPDATE: "_check_lazy_update_variant",
    _GETATTR_FUNCTION: "_check_getattr_variant",
    _DICT_SETITEM: "_check_dict_setitem_variant",
    _DICT_IOR: "_check_dict_ior_variant",
    _DICT_UPDATE: "_check_dict_update_variant",
    _DICT_SETDEFAULT: "_check_dict_setdefault_variant",
    _MAPPING_KEY_DELETE: "_check_mapping_delete_variant",
}


class ExpressionAnalysis:
    def _constant_expression(
        self,
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        del values, environment
        if not isinstance(node, ast.Constant):
            return _UNKNOWN
        if isinstance(node.value, str):
            return _Value(strings=frozenset({node.value}))
        if isinstance(node.value, int) and not isinstance(node.value, bool):
            return _Value(integers=frozenset({node.value}))
        return _UNKNOWN

    @staticmethod
    def _name_expression(
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        del values
        return environment.get(node.id, _UNKNOWN) if isinstance(node, ast.Name) else _UNKNOWN

    @staticmethod
    def _attribute_expression(
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        del environment
        if not isinstance(node, ast.Attribute):
            return _UNKNOWN
        base = values.get(id(node.value), _UNKNOWN)
        return _Value(kinds=_attribute_kinds(base.kinds, frozenset({node.attr})))

    @staticmethod
    def _formatted_expression(
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        del environment
        if not isinstance(node, ast.FormattedValue):
            return _UNKNOWN
        value = values.get(id(node.value), _UNKNOWN)
        strings = {*value.strings, *(str(integer) for integer in value.integers)}
        return _Value(
            kinds=value.kinds & frozenset({_INDETERMINATE}),
            strings=frozenset(strings),
        )

    def _joined_string_expression(
        self,
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        del environment
        if not isinstance(node, ast.JoinedStr):
            return _UNKNOWN
        combined = _Value(strings=frozenset({""}))
        for part in node.values:
            combined = self._combine_strings(node, combined, values.get(id(part), _UNKNOWN))
        return combined

    def _add_expression(
        self,
        node: ast.BinOp,
        values: dict[int, _Value],
    ) -> _Value:
        left = values.get(id(node.left), _UNKNOWN)
        right = values.get(id(node.right), _UNKNOWN)
        concatenated = self._combine_strings(node, left, right)
        sequences: list[tuple[_Value, ...]] = []
        for left_sequence in left.sequences:
            for right_sequence in right.sequences:
                self.budget.spend(node)
                sequences.append(left_sequence + right_sequence)
                self.budget.check_alternatives(node, len(sequences))
        return _Value(
            kinds=concatenated.kinds,
            strings=concatenated.strings,
            sequences=tuple(sequences),
        )

    def _sequence_expression(
        self,
        node: ast.Tuple | ast.List,
        values: dict[int, _Value],
    ) -> _Value:
        sequences: list[tuple[_Value, ...]] = [()]
        for element in node.elts:
            value = values.get(id(element), _UNKNOWN)
            if not isinstance(element, ast.Starred):
                sequences = [(*sequence, value) for sequence in sequences]
                continue
            if _INDETERMINATE in value.kinds or not value.sequences:
                return _Value(kinds=frozenset({_INDETERMINATE}))
            sequences = self._expand_sequence_carrier(element, value, sequences)
            if not sequences:
                return _Value(kinds=frozenset({_INDETERMINATE}))
        return _Value(sequences=tuple(sequences))

    def _expand_sequence_carrier(
        self,
        node: ast.Starred,
        value: _Value,
        sequences: list[tuple[_Value, ...]],
    ) -> list[tuple[_Value, ...]]:
        expanded: list[tuple[_Value, ...]] = []
        for sequence in sequences:
            for carrier in value.sequences:
                self.budget.spend(node)
                expanded.append((*sequence, *carrier))
                if len(expanded) > _MAX_ABSTRACT_ALTERNATIVES:
                    return []
        return expanded

    @staticmethod
    def _set_expression(
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        del environment
        if not isinstance(node, ast.Set):
            return _UNKNOWN
        if any(isinstance(element, ast.Starred) for element in node.elts):
            return _Value(kinds=frozenset({_INDETERMINATE}))
        return _Value(sequences=(tuple(values.get(id(item), _UNKNOWN) for item in node.elts),))

    def _dict_expression(
        self,
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        del environment
        if not isinstance(node, ast.Dict):
            return _UNKNOWN
        entries: list[_MapEntry] = []
        for key, value_node in zip(node.keys, node.values, strict=True):
            value = values.get(id(value_node), _UNKNOWN)
            if key is None:
                entries.extend(self._mapping_entries(value))
            else:
                entries.append(_MapEntry(values.get(id(key), _UNKNOWN), value))
        return _Value(mappings=(tuple(entries),))

    def _conditional_expression(
        self,
        node: ast.IfExp | ast.BoolOp,
        values: dict[int, _Value],
    ) -> _Value:
        if isinstance(node, ast.IfExp):
            candidates = [
                values.get(id(node.body), _UNKNOWN),
                values.get(id(node.orelse), _UNKNOWN),
            ]
        else:
            candidates = [values.get(id(value), _UNKNOWN) for value in node.values]
        return _merge_values(candidates, budget=self.budget, node=node)

    @staticmethod
    def _starred_expression(
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        del environment
        return values.get(id(node.value), _UNKNOWN) if isinstance(node, ast.Starred) else _UNKNOWN

    def _named_expression(
        self,
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        if not isinstance(node, ast.NamedExpr):
            return _UNKNOWN
        value = values.get(id(node.value), _UNKNOWN)
        self._bind_target(node.target, value, environment)
        return value

    def _subscript_expression(
        self,
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        del environment
        if not isinstance(node, ast.Subscript):
            return _UNKNOWN
        base = values.get(id(node.value), _UNKNOWN)
        index = values.get(id(node.slice), _UNKNOWN)
        self._check_sys_modules_subscript(node, base, index)
        candidates = self._subscript_candidates(base, index)
        return _merge_values(candidates, budget=self.budget, node=node) if candidates else _UNKNOWN

    def _check_sys_modules_subscript(
        self, node: ast.Subscript, base: _Value, index: _Value
    ) -> None:
        if _SYS_MODULES not in base.kinds:
            return
        self._require_determinate(node, index)
        self._append_targets(
            node,
            "FORBIDDEN_SYS_MODULES_ALIAS",
            index.strings,
            "sys.modules references the deleted contract namespace",
        )

    @staticmethod
    def _subscript_candidates(base: _Value, index: _Value) -> list[_Value]:
        candidates: list[_Value] = []
        for integer in index.integers:
            for sequence in base.sequences:
                if -len(sequence) <= integer < len(sequence):
                    candidates.append(sequence[integer])
        for mapping in base.mappings:
            candidates.extend(entry.value for entry in mapping if entry.key.strings & index.strings)
        return candidates

    @staticmethod
    def _sensitive_call_kinds(function: _Value) -> frozenset[str]:
        return function.kinds & frozenset(
            {
                _DICT_IOR,
                _DICT_SETDEFAULT,
                _DICT_SETITEM,
                _DICT_UPDATE,
                _DYNAMIC_IMPORT,
                _GETATTR_FUNCTION,
                _LAZY_EXPORTS_KEY_CALL,
                _LAZY_EXPORTS_UPDATE,
                _MAPPING_KEY_DELETE,
                _SYS_MODULES_KEY_CALL,
                _SYS_MODULES_UPDATE,
            }
        )

    @staticmethod
    def _supported_call_kinds() -> frozenset[str]:
        return frozenset(
            {
                _DICT_FUNCTION,
                _DICT_IOR,
                _DICT_SETDEFAULT,
                _DICT_SETITEM,
                _DICT_UPDATE,
                _DYNAMIC_IMPORT,
                _GETATTR_FUNCTION,
                _LAZY_EXPORTS_KEY_CALL,
                _LAZY_EXPORTS_UPDATE,
                _MAPPING_KEY_DELETE,
                _MAPPING_READ_ONLY,
                _READ_ONLY_FUNCTION,
                _SYS_MODULES_KEY_CALL,
                _SYS_MODULES_UPDATE,
            }
        )

    def _validate_call_boundary(
        self,
        node: ast.Call,
        function: _Value,
        values: dict[int, _Value],
    ) -> None:
        if _MAPPING_UNSUPPORTED in function.kinds:
            self._record_indeterminate(node, "sensitive mapping method is not statically supported")
        passed = self._call_sensitive_mapping_kinds(node, values)
        if passed and not (function.kinds & self._supported_call_kinds()):
            self._record_indeterminate(
                node, "sensitive mapping crosses an unsupported call boundary"
            )

    def _check_dynamic_import_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        del results
        target = call.argument(0, "name")
        self._require_determinate(node, target)
        self._append_targets(
            node,
            "FORBIDDEN_DYNAMIC_IMPORT",
            target.strings,
            "constant dynamic import targets the deleted contract namespace",
        )

    def _check_sys_modules_key_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        del results
        key = call.argument(0, "key")
        self._require_determinate(node, key)
        self._append_targets(
            node,
            "FORBIDDEN_SYS_MODULES_ALIAS",
            key.strings,
            "sys.modules mutation targets the deleted contract namespace",
        )

    def _check_sys_modules_update_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        del results
        for argument in call.positional:
            self._check_mapping_keys(
                node, argument, "sys.modules update targets the deleted contract namespace"
            )
        for name, value in call.keywords:
            self._append_targets(
                node,
                "FORBIDDEN_SYS_MODULES_ALIAS",
                {name},
                "sys.modules update targets the deleted contract namespace",
            )
            self._require_determinate(node, value)

    def _check_lazy_key_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        del results
        value = call.argument(1, "value")
        self._require_determinate(node, value)
        self._append_targets(
            node,
            "FORBIDDEN_LAZY_EXPORT_TARGET",
            value.strings,
            "lazy export mutation targets the deleted contract namespace",
        )

    def _check_lazy_update_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        del results
        for argument in call.positional:
            self._check_mapping_values(
                node, argument, "lazy export update targets the deleted contract namespace"
            )
        for _, value in call.keywords:
            self._require_determinate(node, value)
            self._append_targets(
                node,
                "FORBIDDEN_LAZY_EXPORT_TARGET",
                value.strings,
                "lazy export update targets the deleted contract namespace",
            )

    def _check_getattr_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        base = call.argument(0, "object")
        attribute = call.argument(1, "name")
        self._require_determinate(node, attribute)
        results.append(_Value(kinds=_attribute_kinds(base.kinds, attribute.strings)))

    def _check_dict_setitem_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        del results
        self._check_direct_setitem(
            node,
            call.argument(0, "self"),
            call.argument(1, "key"),
            call.argument(2, "value"),
        )

    def _check_dict_ior_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        del results
        self._check_direct_ior(node, call.argument(0, "self"), call.argument(1, "value"))

    def _check_dict_update_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        del results
        self._check_direct_update(
            node, call.argument(0, "self"), call.positional[1:], call.keywords
        )

    def _check_dict_setdefault_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        del results
        self._check_direct_setdefault(
            node,
            call.argument(0, "self"),
            call.argument(1, "key"),
            call.argument(2, "default"),
        )

    def _check_mapping_delete_variant(
        self, node: ast.Call, call: _ExpandedCall, results: list[_Value]
    ) -> None:
        del results
        key = call.argument(0, "key")
        self._require_determinate(node, key)
        self._append_targets(
            node,
            "FORBIDDEN_SYS_MODULES_ALIAS",
            key.strings,
            "mapping deletion targets the deleted contract namespace",
        )

    def _apply_call_variant(
        self,
        node: ast.Call,
        call: _ExpandedCall,
        function_kinds: frozenset[str],
        results: list[_Value],
    ) -> None:
        for kind in function_kinds & _CALL_HANDLER_NAMES.keys():
            handler = getattr(self, _CALL_HANDLER_NAMES[kind])
            handler(node, call, results)

    def _call_expression(
        self,
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        del environment
        if not isinstance(node, ast.Call):
            return _UNKNOWN
        function = values.get(id(node.func), _UNKNOWN)
        self._validate_call_boundary(node, function, values)
        sensitive_kinds = self._sensitive_call_kinds(function)
        variants = (
            self._expand_sensitive_call(node, values, function.kinds) if sensitive_kinds else ()
        )
        results: list[_Value] = []
        for call in variants:
            self._apply_call_variant(node, call, function.kinds, results)
        if results:
            return _merge_values(results, budget=self.budget, node=node)
        if _DICT_FUNCTION in function.kinds:
            return self._dict_value(node, values)
        return _UNKNOWN

    def _compute_expression(
        self,
        node: ast.expr,
        values: dict[int, _Value],
        environment: dict[str, _Value],
    ) -> _Value:
        handler_name = _EXPRESSION_HANDLER_NAMES.get(type(node))
        if handler_name is not None:
            return getattr(self, handler_name)(node, values, environment)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
            return self._add_expression(node, values)
        if isinstance(node, (ast.Tuple, ast.List)):
            return self._sequence_expression(node, values)
        if isinstance(node, (ast.IfExp, ast.BoolOp)):
            return self._conditional_expression(node, values)
        return _UNKNOWN

    def _eval_expression(
        self,
        root: ast.expr,
        environment: dict[str, _Value],
        children: list[ast.AST],
        *,
        initial_depth: int = 0,
        lexical_parent: dict[str, _Value] | None = None,
    ) -> _Value:
        if isinstance(root, _COMPREHENSION_NODES):
            return self._eval_comprehension(
                root,
                environment,
                children,
                depth=initial_depth,
                lexical_parent=lexical_parent,
            )
        if isinstance(root, ast.Lambda):
            self._scan_lambda_definition(root, environment, children)
            return _UNKNOWN

        values: dict[int, _Value] = {}
        stack: list[tuple[ast.expr, bool, int]] = [(root, False, initial_depth)]
        while stack:
            node, expanded, depth = stack.pop()
            self.budget.spend(node)
            self.budget.check_depth(node, depth)
            if expanded:
                values[id(node)] = self._compute_expression(node, values, environment)
                continue
            if isinstance(node, _COMPREHENSION_NODES):
                values[id(node)] = self._eval_comprehension(
                    node,
                    environment,
                    children,
                    depth=depth,
                    lexical_parent=lexical_parent,
                )
                continue
            if isinstance(node, ast.Lambda):
                self._scan_lambda_definition(node, environment, children)
                values[id(node)] = _UNKNOWN
                continue
            stack.append((node, True, depth))
            for child in reversed(_expression_children(node)):
                stack.append((child, False, depth + 1))
        return values.get(id(root), _UNKNOWN)

    def _iter_element(self, node: ast.AST, iterable: _Value) -> _Value:
        candidates = [item for sequence in iterable.sequences for item in sequence]
        for mapping in iterable.mappings:
            candidates.extend(entry.key for entry in mapping)
        return _merge_values(candidates, budget=self.budget, node=node) if candidates else _UNKNOWN

    def _eval_comprehension(
        self,
        node: ast.ListComp | ast.SetComp | ast.DictComp | ast.GeneratorExp,
        environment: dict[str, _Value],
        children: list[ast.AST],
        *,
        depth: int,
        lexical_parent: dict[str, _Value] | None,
    ) -> _Value:
        self.budget.check_depth(node, depth)
        comprehension_parent = (
            lexical_parent
            if lexical_parent is not None
            else self._class_lexical_parent
            if self._class_lexical_parent is not None
            else environment
        )
        local = dict(comprehension_parent)
        for index, generator in enumerate(node.generators):
            iterator_environment = environment if index == 0 else local
            iterable = self._eval_expression(
                generator.iter,
                iterator_environment,
                children,
                initial_depth=depth + 1,
                lexical_parent=local,
            )
            self._bind_target(generator.target, self._iter_element(generator.iter, iterable), local)
            for condition in generator.ifs:
                self._eval_expression(
                    condition,
                    local,
                    children,
                    initial_depth=depth + 1,
                    lexical_parent=local,
                )
        if isinstance(node, ast.DictComp):
            key = self._eval_expression(
                node.key,
                local,
                children,
                initial_depth=depth + 1,
                lexical_parent=local,
            )
            value = self._eval_expression(
                node.value,
                local,
                children,
                initial_depth=depth + 1,
                lexical_parent=local,
            )
            return _Value(mappings=((_MapEntry(key, value),),))
        element = self._eval_expression(
            node.elt,
            local,
            children,
            initial_depth=depth + 1,
            lexical_parent=local,
        )
        return _Value(sequences=((element,),))

    def _bind_target(
        self,
        target: ast.AST,
        value: _Value,
        environment: dict[str, _Value],
    ) -> None:
        pending: list[tuple[ast.AST, _Value]] = [(target, value)]
        while pending:
            current, current_value = pending.pop()
            self.budget.spend(current)
            if isinstance(current, ast.Name):
                environment[current.id] = current_value
                continue
            if isinstance(current, ast.Starred):
                pending.append((current.value, current_value))
                continue
            if not isinstance(current, (ast.Tuple, ast.List)):
                continue
            for index, child in enumerate(current.elts):
                child_value = self._target_child_value(current, current_value, index, child)
                pending.append((child, child_value))

    def _target_child_value(
        self,
        target: ast.Tuple | ast.List,
        value: _Value,
        index: int,
        child: ast.expr,
    ) -> _Value:
        candidates: list[_Value] = []
        for sequence in value.sequences:
            if isinstance(child, ast.Starred):
                remaining = len(target.elts) - index - 1
                stop = len(sequence) - remaining if remaining else len(sequence)
                if stop >= index:
                    candidates.append(_Value(sequences=(sequence[index:stop],)))
            elif index < len(sequence):
                candidates.append(sequence[index])
        return _merge_values(candidates, budget=self.budget, node=child) if candidates else _UNKNOWN

    def _definition_expressions(
        self, node: ast.FunctionDef | ast.AsyncFunctionDef | ast.ClassDef
    ) -> tuple[ast.expr, ...]:
        expressions: list[ast.expr] = list(node.decorator_list)
        type_parameters = getattr(node, "type_params", ())
        for parameter in type_parameters:
            expressions.extend(_expression_children(parameter))
        if isinstance(node, ast.ClassDef):
            expressions.extend(node.bases)
            expressions.extend(keyword.value for keyword in node.keywords)
            return tuple(expressions)
        arguments = node.args
        expressions.extend(arguments.defaults)
        expressions.extend(value for value in arguments.kw_defaults if value is not None)
        for argument in (
            *arguments.posonlyargs,
            *arguments.args,
            *arguments.kwonlyargs,
        ):
            if argument.annotation is not None:
                expressions.append(argument.annotation)
        if arguments.vararg is not None and arguments.vararg.annotation is not None:
            expressions.append(arguments.vararg.annotation)
        if arguments.kwarg is not None and arguments.kwarg.annotation is not None:
            expressions.append(arguments.kwarg.annotation)
        if node.returns is not None:
            expressions.append(node.returns)
        return tuple(expressions)

    def _scan_definition(
        self,
        node: ast.FunctionDef | ast.AsyncFunctionDef | ast.ClassDef,
        environment: dict[str, _Value],
        children: list[ast.AST],
    ) -> None:
        for expression in self._definition_expressions(node):
            self._eval_expression(expression, environment, children)
        environment[node.name] = _UNKNOWN
        if node not in children:
            children.append(node)

    def _scan_lambda_definition(
        self,
        node: ast.Lambda,
        environment: dict[str, _Value],
        children: list[ast.AST],
    ) -> None:
        for expression in node.args.defaults:
            self._eval_expression(expression, environment, children)
        for expression in node.args.kw_defaults:
            if expression is not None:
                self._eval_expression(expression, environment, children)
        for argument in (
            *node.args.posonlyargs,
            *node.args.args,
            *node.args.kwonlyargs,
        ):
            if argument.annotation is not None:
                self._eval_expression(argument.annotation, environment, children)
        if node not in children:
            children.append(node)

    def _scope_declarations(self, scope: ast.AST) -> tuple[set[str], set[str], set[str]]:
        local: set[str] = set()
        global_names: set[str] = set()
        nonlocal_names: set[str] = set()
        stack: list[tuple[ast.AST, int]] = [(node, 0) for node in reversed(_scope_body(scope))]
        while stack:
            node, depth = stack.pop()
            self.budget.spend(node)
            self.budget.check_depth(node, depth)
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                local.add(node.name)
                continue
            if isinstance(node, ast.Lambda):
                continue
            if isinstance(node, _COMPREHENSION_NODES):
                continue
            if isinstance(node, ast.Global):
                global_names.update(node.names)
                continue
            if isinstance(node, ast.Nonlocal):
                nonlocal_names.update(node.names)
                continue
            local.update(self._local_declaration_names(node))
            stack.extend((child, depth + 1) for child in reversed(list(ast.iter_child_nodes(node))))
        local.difference_update(global_names | nonlocal_names)
        return local, global_names, nonlocal_names

    @staticmethod
    def _local_declaration_names(node: ast.AST) -> set[str]:
        if isinstance(node, ast.Import):
            return {alias.asname or alias.name.split(".", maxsplit=1)[0] for alias in node.names}
        if isinstance(node, ast.ImportFrom):
            return {alias.asname or alias.name for alias in node.names}
        if isinstance(node, ast.ExceptHandler) and node.name is not None:
            return {node.name}
        if isinstance(node, ast.MatchAs) and node.name is not None:
            return {node.name}
        if isinstance(node, ast.MatchStar) and node.name is not None:
            return {node.name}
        if isinstance(node, ast.MatchMapping) and node.rest is not None:
            return {node.rest}
        if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
            return {node.id}
        return set()
