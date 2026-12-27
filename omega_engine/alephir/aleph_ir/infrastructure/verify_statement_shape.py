"""Statement-shape prefilter for the verifier (infrastructure). Layer: infrastructure. Owns classify_statement_contract: a syntactic shape classification of a caller-supplied statement. PREFILTER ONLY: its verdict is never promotion authority; promotion requires the Lean replay in verify_replay plus the elaborated classification in verify_elaborated.

AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field, replace
from pathlib import Path

from ..domain import schemas as _schemas


from .verify_common import _INFIX, _KIND_TO_CLASS, _OPAQUE_KEYWORDS, _TOKEN_RE


class _ShapeParseError(ValueError):
    pass


@dataclass(frozen=True)
class ContractVerdict:
    """Whether a statement shape validates the claimed edge contract."""
    validated: bool
    shape: str | None        # e.g. "iff", "separating-instance", None
    detail: str


def _tokenize_statement(text):
    tokens, pos = [], 0
    while pos < len(text):
        if text[pos:].strip() == "":
            break
        match = _TOKEN_RE.match(text, pos)
        if not match or match.end() == pos:
            raise _ShapeParseError(f"unrecognised token at {text[pos:pos + 12]!r}")
        kind = match.lastgroup
        tokens.append((kind, match.group(kind)))
        pos = match.end()
    tokens.append(("eof", ""))
    return tokens


class _StatementParser:
    def __init__(self, text):
        self.tokens = _tokenize_statement(text)
        self.pos = 0

    def peek(self, ahead=0):
        idx = min(self.pos + ahead, len(self.tokens) - 1)
        return self.tokens[idx]

    def next(self):
        token = self.tokens[self.pos]
        self.pos += 1
        return token

    def expect(self, value):
        kind, got = self.next()
        if got != value:
            raise _ShapeParseError(f"expected {value!r}, got {got!r}")

    def parse(self):
        node = self.parse_expr(0)
        if self.peek()[0] != "eof":
            raise _ShapeParseError(f"trailing tokens at {self.peek()[1]!r}")
        return node

    def parse_expr(self, min_prec):
        kind, value = self.peek()
        if value in ("¬",):
            self.next()
            left = ("not", self.parse_expr(40))
        elif value in ("∀", "∃") or value in ("forall", "exists"):
            left = self._parse_binder()
        elif value == "-":
            self.next()
            left = ("neg", self.parse_atom())
        else:
            left = self._parse_app()
        while True:
            kind, value = self.peek()
            op = _INFIX.get(value)
            if op is None or op[1] < min_prec:
                return left
            self.next()
            node_kind, prec, right_assoc = op
            rhs = self.parse_expr(prec if right_assoc else prec + 1)
            if node_kind in ("cmp", "infix"):
                left = (node_kind, value, left, rhs)
            else:
                left = (node_kind, left, rhs)

    def _parse_binder(self):
        _, value = self.next()
        binder_kind = "forall" if value in ("∀", "forall") else "exists"
        groups = []
        while True:
            kind, value = self.peek()
            if value in ("(", "{", "["):
                closer = {"(": ")", "{": "}", "[": "]"}[value]
                self.next()
                if value == "[":
                    # Instance binder: shape of the body is what matters.
                    self.parse_expr(0)
                    groups.append(((), None))
                else:
                    names = []
                    while self.peek()[0] == "name":
                        names.append(self.next()[1])
                        if self.peek()[1] == ":":
                            break
                    self.expect(":")
                    groups.append((tuple(names), self.parse_expr(0)))
                self.expect(closer)
            elif kind == "name":
                names = []
                while self.peek()[0] == "name":
                    names.append(self.next()[1])
                    if self.peek()[1] in (":", ","):
                        break
                if self.peek()[1] == ":":
                    self.next()
                    groups.append((tuple(names), self.parse_expr(0)))
                else:
                    groups.append((tuple(names), None))
            else:
                raise _ShapeParseError(f"bad binder at {value!r}")
            if self.peek()[1] == ",":
                self.next()
                break
            if self.peek()[0] == "eof":
                raise _ShapeParseError("binder without body")
        return (binder_kind, tuple(groups), self.parse_expr(0))

    def _starts_atom(self):
        kind, value = self.peek()
        if kind in ("num", "str", "quoted"):
            return True
        if kind == "name":
            return value not in _OPAQUE_KEYWORDS and \
                value not in ("forall", "exists")
        return value in ("(", "⟨", "[", "@")

    def _parse_app(self):
        head = self.parse_atom()
        args = []
        while self._starts_atom():
            args.append(self.parse_atom())
        if args:
            return ("app", (head, *args))
        return head

    def parse_atom(self):
        kind, value = self.next()
        if value == "(":
            if self.peek()[1] == ")":
                self.next()
                return ("unit",)
            node = self.parse_expr(0)
            if self.peek()[1] == ":":
                self.next()
                node = ("ascribe", node, self.parse_expr(0))
            self.expect(")")
            return node
        if value == "⟨":
            items = [self.parse_expr(0)]
            while self.peek()[1] == ",":
                self.next()
                items.append(self.parse_expr(0))
            self.expect("⟩")
            return ("tuple", tuple(items))
        if value == "[":
            items = []
            if self.peek()[1] != "]":
                items.append(self.parse_expr(0))
                while self.peek()[1] == ",":
                    self.next()
                    items.append(self.parse_expr(0))
            self.expect("]")
            return ("list", tuple(items))
        if kind == "num":
            return ("num", value.replace("_", ""))
        if kind == "str":
            return ("str", value)
        if value == "@" or kind in ("name", "quoted"):
            if value == "@":
                kind, value = self.next()
                if kind not in ("name", "quoted"):
                    raise _ShapeParseError("expected name after @")
            if value in _OPAQUE_KEYWORDS:
                raise _ShapeParseError(f"opaque construct {value!r}")
            parts = [value]
            universes = None
            while self.peek()[1] == ".":
                next_kind, next_value = self.peek(1)
                if next_value == "{":
                    self.next()  # .
                    self.next()  # {
                    depth, collected = 1, []
                    while depth:
                        tok_kind, tok_value = self.next()
                        if tok_kind == "eof":
                            raise _ShapeParseError("unclosed universe list")
                        if tok_value == "{":
                            depth += 1
                        elif tok_value == "}":
                            depth -= 1
                            if depth == 0:
                                break
                        collected.append(tok_value)
                    universes = tuple(collected)
                    break
                if next_kind in ("name", "quoted", "num"):
                    self.next()  # .
                    parts.append(self.next()[1])
                else:
                    break
            name = ".".join(parts)
            if name.startswith("_root_."):
                name = name[len("_root_."):]
            return ("name", name, universes)
        raise _ShapeParseError(f"unexpected token {value!r}")


def _parse_statement(text):
    if not isinstance(text, str) or not text.strip():
        raise _ShapeParseError("empty statement")
    return _StatementParser(text.strip()).parse()


def _strip_binder(node, binder_kind):
    binders = []
    while node[0] == binder_kind:
        binders.extend(node[1])
        node = node[2]
    return binders, node


def _decl_app(node):
    """(head_name, args) if node is a declaration applied to arguments."""
    if node[0] == "name":
        return node[1], ()
    if node[0] == "app" and node[1][0][0] == "name":
        return node[1][0][1], node[1][1:]
    return None


def _pair_apps(lhs, rhs, left, right):
    """Both sides apply the two declarations to identical arguments."""
    a, b = _decl_app(lhs), _decl_app(rhs)
    if a is None or b is None:
        return False
    if {a[0], b[0]} != {left, right}:
        return False
    if left != right and a[0] == b[0]:
        return False
    return a[1] == b[1]


def _is_eq_shape(node, left, right):
    _, body = _strip_binder(node, "forall")
    return body[0] == "eq" and _pair_apps(body[1], body[2], left, right)


def _is_iff_shape(node, left, right):
    _, body = _strip_binder(node, "forall")
    return body[0] == "iff" and _pair_apps(body[1], body[2], left, right)


def _is_separating_body(body, left, right):
    if body[0] != "and":
        return False
    for positive, negative in ((body[1], body[2]), (body[2], body[1])):
        if negative[0] != "not":
            continue
        a, b = _decl_app(positive), _decl_app(negative[1])
        if a is None or b is None:
            continue
        if {a[0], b[0]} == {left, right} and a[0] != b[0] and a[1] == b[1]:
            return True
    return False


def _is_separating_shape(node, left, right):
    _, body = _strip_binder(node, "forall")
    _, body = _strip_binder(body, "exists")
    _, body = _strip_binder(body, "forall")
    return _is_separating_body(body, left, right)


def _is_and_pair_shape(node, left, right):
    _, body = _strip_binder(node, "forall")
    return body[0] == "and" and _pair_apps(body[1], body[2], left, right)


def _describe_shape(node):
    _, body = _strip_binder(node, "forall")
    _, body = _strip_binder(body, "exists")
    if body[0] in ("eq", "iff", "and", "or", "arrow", "ne"):
        def side(n):
            app = _decl_app(n)
            if app is not None:
                return app[0]
            if n[0] == "not":
                inner = _decl_app(n[1])
                return "¬" + (inner[0] if inner else n[1][0])
            return n[0]
        return f"{body[0]}({side(body[1])}, {side(body[2])})"
    return body[0]


def classify_statement_contract(kind, statement, left, right, hypotheses=()):
    """Surface prefilter: does the statement *as written* have the shape?

    Demoted by MUSE-IR-003 slice A -- this verdict is recorded as
    ``surface_prefilter`` and never gates promotion (see
    ``classify_elaborated_contract``).  In particular it validates
    ``∀ h : False, L ↔ R`` and ``L 0 ↔ R 0``, which elaborated validation
    demotes to vacuous/specialized, and it rejects short names under
    ``open``, which elaborated validation accepts by qualified identity.

    Conservative and structural (never substring/name-mention):

    * ``rfl`` -- generated ``@left = @right := rfl``; valid by construction.
    * ``iff`` -- ``[∀ telescope,] L args ↔ R args`` (either order,
      identical argument ASTs) -> ``proved-logical-iff``.
    * ``propositional`` -- ``[∀ telescope,] L args = R args`` ->
      ``proved-propositional``.
    * ``separating`` -- ``[∀/∃ binders,] L args ∧ ¬ R args`` (either
      order, identical arguments; the pilot adjudication form) ->
      ``verified-separating-counterexample``.
    * ``conditional`` -- ``[∀ telescope,] H₁ → … → conclusion`` where the
      antecedents (a conjunction antecedent is flattened) are exactly the
      recorded ``hypotheses`` as ASTs, and the conclusion is an Eq/Iff/
      separating/And-of-both shape relating the pair -> ``conditional``.

    Unparseable or non-matching statements return ``validated=False``
    as a prefilter signal only.
    """
    if kind == "rfl":
        return ContractVerdict(True, "eq-rfl-generated",
                               "generated @left = @right := rfl check")
    if kind not in _KIND_TO_CLASS:
        return ContractVerdict(False, None, f"unknown check kind {kind!r}")
    try:
        node = _parse_statement(statement)
    except _ShapeParseError as exc:
        return ContractVerdict(False, None,
                               f"statement shape not recognised: {exc}")
    if kind == "iff" and _is_iff_shape(node, left, right):
        return ContractVerdict(True, "iff",
                               "Iff between the two declarations applied "
                               "to identical arguments")
    if kind == "propositional" and _is_eq_shape(node, left, right):
        return ContractVerdict(True, "eq",
                               "Eq between the two declarations applied "
                               "to identical arguments")
    if kind == "separating" and _is_separating_shape(node, left, right):
        return ContractVerdict(True, "separating-instance",
                               "one declaration holds and the other fails "
                               "on identical arguments")
    if kind == "conditional":
        verdict = _conditional_verdict(node, left, right, hypotheses)
        if verdict is not None:
            return verdict
    return ContractVerdict(
        False, None,
        f"statement shape {_describe_shape(node)} does not match the "
        f"claimed {kind!r} edge contract for {left} / {right}")


def _conditional_verdict(node, left, right, hypotheses):
    _, body = _strip_binder(node, "forall")
    antecedents = []
    while body[0] == "arrow":
        antecedent = body[1]
        # Flatten a conjunction antecedent into its conjuncts.
        stack = [antecedent]
        flat = []
        while stack:
            item = stack.pop()
            if item[0] == "and":
                stack.extend((item[2], item[1]))
            else:
                flat.append(item)
        antecedents.extend(flat)
        body = body[2]
    if not antecedents:
        return None
    try:
        recorded = [_parse_statement(h) for h in hypotheses]
    except _ShapeParseError:
        return None
    if recorded != antecedents:
        return ContractVerdict(
            False, None,
            "conditional antecedents do not match the recorded "
            "hypotheses structurally")
    if (_is_eq_shape(body, left, right) or _is_iff_shape(body, left, right)
            or _is_separating_shape(body, left, right)
            or _is_and_pair_shape(body, left, right)):
        return ContractVerdict(
            True, "conditional-implication",
            "implication from exactly the recorded hypotheses to a "
            "conclusion relating the two declarations")
    return None
