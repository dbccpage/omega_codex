"""Lean verification harness for candidate declaration pairs (MUSE-IR-001 slice 4).

AuthorityEffect: None.  This module generates Lean checks, replays them in a
recorded environment, and classifies the *evidence actually obtained*.  It
never deletes, rewrites, or promotes a source declaration.

Method (generalising the pilot ``check.py`` / ``Bridge.lean`` / ``Checked.lean``):

1. Batch-compile ``Trial.lean`` with one single-line theorem per check attempt,
   so compiler errors attribute to exactly one attempt by line number.
2. Clean-recompile only the survivors in ``Checked.lean`` (to
   ``Checked.olean``) together with ``#print axioms`` for each.  Only this
   second compile is positive evidence.  A clean-recompile failure is
   retried in independent work directories until one attempt is isolated
   or the recovery budget is exhausted.  Successful sibling rows are kept.
   The isolated compiler failure stays unresolved.
3. Export each survivor's *elaborated* type (and the candidate
   declarations' types/telescopes) as typed IR trees via
   ``fm/lean/AlephIR/ExportIR.lean --env-query`` and validate the claimed edge
   contract on the elaborated ``Expr`` tree (``classify_elaborated_contract``).
4. Classify per pair from the strongest proved attempt (scope rank, then
   supplied order, so ``[rfl, separating]`` mirrors the pilot adjudication
   and a demoted attempt never blocks a later validated one).

Classes: ``exact-structural`` (same body tree *and* ``rfl``),
``kernel-definitional`` (``rfl`` with different/unknown body trees),
``proved-propositional``, ``proved-logical-iff``, ``conditional``
(hypotheses recorded, not discharged), ``verified-separating-counterexample``,
``specialized-agreement``, ``vacuous-no-promotion``,
``kernel-checked-statement``, and ``unresolved``.

Elaborated-proposition contract (MUSE-IR-003 slice A; supersedes the
MUSE-IR-002 slice B surface-shape gate): a replayed proof only shows the
supplied statement, as elaborated, is true.  Promotion requires the
elaborated type tree to match the claimed relation at a recorded scope
(row field ``scope``): ``declaration-wide-definitional`` (generated
``@L = @R := rfl``), ``full-domain-logical-equivalence`` (``∀`` binders
exactly the declaration telescope, applied identically to both heads,
matching binder types and universe instantiations), ``conditional-equivalence``
(extra hypothesis binders/antecedents recorded in ``elaborated_hypotheses``;
promoted only as the conditional relation, never unconditional),
``separating-witness`` (``∃`` binders or a concrete instance
``L args ∧ ¬ R args``, instance recorded), ``specialized-agreement``
(concrete/partial/diagonal/permuted arguments, differing implicit
instance arguments, or differing universe instantiations; recorded in
``elaborated_arguments``/``left_universes``/``right_universes``,
``edge_promoted=False``), ``vacuous-no-promotion`` (a ``False``/``Empty``
hypothesis binder, e.g. ``∀ h : False, L ↔ R``; never promoted), or
``kernel-checked-statement`` (shape/kind mismatch, or elaborated export
unavailable/failed -- then *nothing* promotes, not even ``rfl``).  The
Python surface parser (``classify_statement_contract``) is demoted to a
prefilter recorded in ``surface_prefilter``; it neither promotes nor
blocks -- constant identity, binder types, implicit/explicit arguments,
hypotheses, and universe instantiations are read from the elaborated
tree, so e.g. short names under ``open`` validate by their elaborated
qualified identity.  Caller ``kind`` must still agree with the elaborated
conclusion shape (``iff``/``Eq``/separating/conditional family).  A failed
``rfl`` is
*unresolved*, never inequivalence:
only a replayed separating instance licenses a negative edge (spec section 4
production gate).  A survivor whose axiom audit contains ``sorryAx`` is
demoted to ``unresolved`` -- an admitted proof is not evidence.  Other axioms
(e.g. ``Classical.choice``, ``Quot.sound``, ``propext``) are recorded per
edge, exactly as used; an observed dependency does not prove necessity.

Toolchain: checks run under Lean 4.35.0 here, labelled ``toolchain-upgraded``
relative to the pilot's pinned 4.33.0.  The label and full version string are
recorded on every row; no cross-toolchain claim is made.

Rows are JSON objects carrying the ``checked_edge`` fields ``left``, ``right``,
``class``, ``proof``, ``owner``, ``axioms``, ``toolchain``, ``env_digest``
(plus attempt-level detail and aliases for the index relation).  Rows also
carry the shared evidence-schema fields (``aleph_ir.schemas``,
MUSE-IR-002 slice D): ``schema_version``, coarse ``evidence``
(RFL/IFF/SEPARATED/UNRESOLVED, mapped from ``class``), and
``toolchain_version`` (bare version normalized from the full recorded
``toolchain`` string, which is preserved verbatim), so consumers such as
``evaluate.load_edges`` ingest verifier output with no manual conversion.

Environment fingerprint: ``env_digest`` (alias
``env_partial_fingerprint``) is a *partial* replay fingerprint, not a
provenance binding, and must not be used as one
(``env_provenance_binding_use="prohibited"`` on every row).  The manifest
behind it (``VerifyResult.env_manifest``; the ``compute_env_digest``
payload) hashes the compiler executable contents, the preamble, and the
resolved ``.olean`` artifacts of the direct imports plus their transitive
closure as discovered from module sources, and records the working
directory, the effective ``LEAN_PATH`` value, and the search roots used.
Known gaps (shared libraries, unrecorded environment variables,
elaboration-time IO, the implicit ``Init`` prelude closure, transitive
imports of ``.olean``-only modules) are listed in the manifest's
``completeness.gaps``; see ``compute_env_digest``.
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

try:  # shared evidence schema (normal package import)
    from ..domain import schemas as _schemas
except ImportError:  # pragma: no cover - loose-script use
    _schemas = None  # type: ignore

CLASSES = (
    "exact-structural",
    "kernel-definitional",
    "proved-propositional",
    "proved-logical-iff",
    "conditional",
    "verified-separating-counterexample",
    "specialized-agreement",
    "vacuous-no-promotion",
    "kernel-checked-statement",
    "unresolved",
)

# Elaborated-contract scope classes (row/attempt field ``scope``).
SCOPES = (
    "declaration-wide-definitional",
    "full-domain-logical-equivalence",
    "specialized-agreement",
    "conditional-equivalence",
    "separating-witness",
    "vacuous-no-promotion",
    "kernel-checked-statement",
)
# Strongest proved attempt wins; ties keep supplied order.
_SCOPE_RANK = {
    "declaration-wide-definitional": 5,
    "full-domain-logical-equivalence": 5,
    "separating-witness": 5,
    "conditional-equivalence": 4,
    "specialized-agreement": 3,
    "vacuous-no-promotion": 2,
    "kernel-checked-statement": 1,
}

# The environment digest is a partial replay fingerprint.  It is labelled
# as such in every output row and must never be used to bind provenance:
# completeness cannot be guaranteed (see compute_env_digest gaps).
ENV_FINGERPRINT_KIND = "partial-replay-fingerprint"
ENV_PROVENANCE_BINDING_USE = "prohibited"

CHECK_KINDS = ("rfl", "iff", "propositional", "conditional", "separating")

_KIND_TO_CLASS = {
    "iff": "proved-logical-iff",
    "propositional": "proved-propositional",
    "conditional": "conditional",
    "separating": "verified-separating-counterexample",
}

NAMESPACE = "AlephIRCheck"
DEFAULT_LEAN = os.path.expanduser(
    "~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")
PILOT_TOOLCHAIN_VERSION = "4.33.0"
TOOLCHAIN_LABEL = "toolchain-upgraded"

# Lean keywords that may not appear as an unquoted name component.
_KEYWORDS = frozenset({
    "theorem", "def", "axiom", "import", "namespace", "end", "universe",
    "variable", "open", "section", "sorry", "admit", "example", "instance",
    "structure", "class", "inductive", "abbrev", "opaque", "private",
    "protected", "partial", "unsafe", "macro", "syntax", "elab", "where",
    "match", "fun", "let", "have", "show", "by", "do", "return", "if",
    "then", "else", "forall", "exists",
})

_IDENT = r"[A-Za-z_][A-Za-z0-9_']*"
_QUOTED = r"«[^»\s#;]+»"
_NAME_RE = re.compile(rf"(?:{_IDENT}|{_QUOTED})(?:\.(?:{_IDENT}|{_QUOTED}))*")
# Tokens that must never appear in a supplied statement / proof term / preamble.
_FORBIDDEN_TOKENS = re.compile(
    r"(?<![A-Za-z0-9_'.])(?:sorry|admit|native_decide|axiom)(?![A-Za-z0-9_'])")
_UNIVERSE_NAMES = ("u", "v", "w")


def validate_name(name, what="name"):
    """Reject unsafe declaration/module names (pilot-style, strengthened).

    Each dot-separated component is a plain identifier or a ``«quoted»``
    component (as in ``Aleph.«0.2.1.3.0.FiniteReportWidth»``); keywords,
    whitespace, and punctuation that could break out of the generated
    theorem line are refused.
    """
    if not isinstance(name, str) or not _NAME_RE.fullmatch(name):
        raise ValueError(f"unsafe {what}: {name!r}")
    for comp in name.split("."):
        if comp in _KEYWORDS:
            raise ValueError(f"unsafe {what} (keyword component): {name!r}")
    return name


def _validate_code_fragment(text, what):
    """A statement/proof fragment: single line, no commands, no admissions."""
    if not isinstance(text, str) or not text.strip():
        raise ValueError(f"empty {what}")
    if "\n" in text or "\r" in text:
        raise ValueError(f"{what} must be a single line: {text!r}")
    if "#" in text or ";" in text:
        raise ValueError(f"{what} contains a command separator: {text!r}")
    if _FORBIDDEN_TOKENS.search(text):
        raise ValueError(f"{what} contains a forbidden token: {text!r}")
    return text.strip()


def universe_names(count):
    if not isinstance(count, int) or isinstance(count, bool) or not 0 <= count <= 8:
        raise ValueError(f"universe_count out of supported range 0..8: {count!r}")
    names = list(_UNIVERSE_NAMES[:count])
    names += [f"u{i}" for i in range(3, count)]
    return names


def explicit_ref(name, count):
    """``@Name`` or ``@Name.{u, v, w}`` -- explicit universe parameters."""
    validate_name(name)
    if count == 0:
        return "@" + name
    return "@" + name + ".{" + ", ".join(universe_names(count)) + "}"


# ---------------------------------------------------------------------------
# Structural statement-shape checker (MUSE-IR-002 slice B; demoted to a
# surface prefilter by MUSE-IR-003 slice A).
#
# A conservative recursive-descent parser for the single-line Lean Prop
# fragments accepted as check statements.  It is recorded per attempt as
# ``surface_prefilter`` for diagnostics only: it cannot see hypothesis
# binders (∀ h : False, ...), specialized arguments (L 0 ↔ R 0), implicit
# arguments, or universe instantiations, so it neither promotes nor blocks.
# Promotion is decided solely by ``classify_elaborated_contract`` on the
# exported elaborated type tree.  Name-mention/substring tests are not
# used anywhere in classification.
#
# AST nodes are tuples: ("name", dotted_name, universes|None),
# ("app", (head, arg, ...)), ("forall"/"exists", binders, body),
# ("and"/"or"/"iff"/"arrow"/"eq"/"ne", lhs, rhs), ("not", x),
# ("cmp"/"infix", op, lhs, rhs), ("ascribe", x, type), ("tuple", items),
# ("list", items), ("num"/"str", text), ("unit",), ("neg", x).
# Parentheses are transparent.  Argument equality is AST equality.

class _ShapeParseError(ValueError):
    pass


@dataclass(frozen=True)
class ContractVerdict:
    """Whether a statement shape validates the claimed edge contract."""
    validated: bool
    shape: str | None        # e.g. "iff", "separating-instance", None
    detail: str


_IDENT_START = r"A-Za-z_\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u024f\u0370-\u03ff\u1f00-\u1fff"
_IDENT_CONT = _IDENT_START + r"0-9'"
_TOKEN_RE = re.compile(
    r"\s*(?:"
    r"(?P<quoted>«[^»]+»)"
    rf"|(?P<name>[{_IDENT_START}][{_IDENT_CONT}]*[!?]?)"
    r"|(?P<num>0[xX][0-9a-fA-F_]+|[0-9][0-9_]*)"
    r'|(?P<str>"(?:[^"\\]|\\.)*")'
    r"|(?P<sym><->|->|↔|→|∧|∨|¬|∀|∃|≠|≤|≥|⟨|⟩|\+\+|::|∘|·)"
    r"|(?P<punct>[()\[\]{},:=<>+\-*/%^@.])"
    r")")
_OPAQUE_KEYWORDS = frozenset({
    "fun", "let", "match", "if", "then", "else", "do", "by", "have",
    "show", "return", "where", "instance", "structure", "class",
})
_INFIX = {  # token -> (node kind, precedence, right-associative)
    "↔": ("iff", 20, False), "<->": ("iff", 20, False),
    "→": ("arrow", 25, True), "->": ("arrow", 25, True),
    "∨": ("or", 30, True),
    "∧": ("and", 35, True),
    "=": ("eq", 50, False), "≠": ("ne", 50, False),
    "<": ("cmp", 50, False), ">": ("cmp", 50, False),
    "≤": ("cmp", 50, False), "≥": ("cmp", 50, False),
    "++": ("infix", 65, True), "::": ("infix", 65, True),
    "+": ("infix", 65, False), "-": ("infix", 65, False),
    "*": ("infix", 70, False), "/": ("infix", 70, False),
    "%": ("infix", 70, False), "^": ("infix", 80, True),
    "∘": ("infix", 80, True),
}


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


# ---------------------------------------------------------------------------
# Elaborated-proposition contract validation (MUSE-IR-003 slice A).
#
# Operates on ExportIR typed-IR trees of the *elaborated* verification
# theorem type and of the two candidate declarations (constant identities,
# universe instantiations, binder types/infos, implicit+explicit argument
# spines, hypothesis binders).  Tree encoding (fm/lean/AlephIR/ExportIR.lean):
# ["c", name_tree, [level, ...]], ["@", f, x], ["pi", binder_info, dom, body],
# ["lam", binder_info, dom, body], ["v", de_bruijn_index], ["sort", level],
# ["nat", n], ...; levels ["0"], ["s", l], ["max"/"imax", l, r], ["u", i]
# (i-th level parameter of the exported declaration), ["param", name_tree].
# Binder info: 0 default, 1 implicit, 2 strict-implicit, 3 instance-implicit.
#
# Reproduced false promotions this replaces (Lean 4.35.0, surface gate):
#   (1) ∀ h : False, A.P ↔ B.Q  (P := True, Q := False) -> proved-logical-iff
#   (2) ∀ h : False, A.P ∧ ¬ B.Q (both True)           -> separating
#   (3) A.P 0 ↔ B.Q 0 (P n := n = 0, Q n := True)       -> proved-logical-iff
# All three are now vacuous-no-promotion / vacuous-no-promotion /
# specialized-agreement respectively (tests/test_ir003_contract.py).

_BINDER_INFO_NAMES = {0: "default", 1: "implicit", 2: "strict-implicit",
                      3: "instance-implicit"}
_VACUOUS_HYPOTHESIS_HEADS = frozenset({"False", "Empty"})


@dataclass
class ElaboratedVerdict:
    """Scope verdict for one proved attempt, from its elaborated type."""
    scope: str
    shape: str | None          # conclusion shape: iff/eq/and/separating-instance
    detail: str
    cls: str                   # row class this attempt would produce
    edge_promoted: bool        # promoted at the recorded scope/relation
    unconditional_edge_promoted: bool
    hypotheses: list = field(default_factory=list)   # elaborated hypothesis records
    arguments: list = field(default_factory=list)    # left argument trees
    right_arguments: list = field(default_factory=list)
    left_universes: list = field(default_factory=list)
    right_universes: list = field(default_factory=list)
    differing_implicit_positions: list = field(default_factory=list)
    witness: dict | None = None
    vacuous_hypothesis: bool = False
    binders: list = field(default_factory=list)
    proposition_tree: object = None  # elaborated type tree of the check

    @property
    def validated(self):
        return self.edge_promoted

    def to_dict(self):
        return {
            "scope": self.scope, "shape": self.shape, "detail": self.detail,
            "class": self.cls, "edge_promoted": self.edge_promoted,
            "unconditional_edge_promoted": self.unconditional_edge_promoted,
            "hypotheses": self.hypotheses, "arguments": self.arguments,
            "right_arguments": self.right_arguments,
            "left_universes": self.left_universes,
            "right_universes": self.right_universes,
            "differing_implicit_positions":
                self.differing_implicit_positions,
            "witness": self.witness,
            "vacuous_hypothesis": self.vacuous_hypothesis,
            "binders": self.binders,
            "proposition_tree": self.proposition_tree,
        }


def _normalize_decl_name(name):
    """``A.«0.2.odd»`` and the tree reconstruction ``A.0.2.odd`` agree."""
    return name.replace("«", "").replace("»", "") if isinstance(name, str) \
        else name


def _tree_const(tree):
    """(qualified_name, universe_levels) if tree is a constant, else None."""
    if not (isinstance(tree, list) and len(tree) == 3 and tree[0] == "c"):
        return None
    parts, node = [], tree[1]
    while node is not None:
        if not (isinstance(node, list) and len(node) == 2):
            return None
        parts.append(str(node[1]))
        node = node[0]
    return ".".join(reversed(parts)), tree[2]


def _tree_spine(tree):
    """(head_tree, [arg, ...]) flattening application nodes."""
    args = []
    while isinstance(tree, list) and len(tree) == 3 and tree[0] == "@":
        args.append(tree[2])
        tree = tree[1]
    return tree, args[::-1]


def _peel_pi(tree):
    """([(binder_info, dom_tree), ...], body) for a pi telescope."""
    binders = []
    while isinstance(tree, list) and len(tree) == 4 and tree[0] == "pi":
        binders.append((tree[1], tree[2]))
        tree = tree[3]
    return binders, tree


def _occurs_bvar(tree, index, depth=0):
    """Does de Bruijn ``index`` (at the top) occur in ``tree``?"""
    if not isinstance(tree, list) or not tree:
        return False
    tag = tree[0]
    if tag == "v":
        return len(tree) == 2 and tree[1] == index + depth
    if tag in ("pi", "lam") and len(tree) == 4:
        return (_occurs_bvar(tree[2], index, depth)
                or _occurs_bvar(tree[3], index, depth + 1))
    if tag == "let" and len(tree) == 5:
        return (_occurs_bvar(tree[2], index, depth)
                or _occurs_bvar(tree[3], index, depth)
                or _occurs_bvar(tree[4], index, depth + 1))
    return any(_occurs_bvar(child, index, depth)
               for child in tree[1:] if isinstance(child, list))


def _subst_levels(tree, levels):
    """Replace level-parameter nodes ["u", i] by ``levels[i]`` (deep copy).

    Used to instantiate a declaration telescope (encoded against the
    declaration's own level parameters) at the universe instantiation
    appearing on its head in the check theorem (encoded against the check
    theorem's level parameters), so binder types compare in one encoding.
    """
    if isinstance(tree, list):
        if len(tree) == 2 and tree[0] == "u" and isinstance(tree[1], int) \
                and 0 <= tree[1] < len(levels):
            return json.loads(json.dumps(levels[tree[1]]))
        return [_subst_levels(child, levels) for child in tree]
    return tree


def _is_vacuous_type(tree):
    const = _tree_const(tree)
    return const is not None and const[0] in _VACUOUS_HYPOTHESIS_HEADS \
        and not const[1]


def _kernel_verdict(detail, shape=None):
    return ElaboratedVerdict(
        scope="kernel-checked-statement", shape=shape, detail=detail,
        cls="kernel-checked-statement", edge_promoted=False,
        unconditional_edge_promoted=False)


def classify_elaborated_contract(kind, left, right, same_body,
                                 check_record, left_record, right_record,
                                 export_detail=""):
    """Validate a proved attempt's elaborated type against its contract.

    ``check_record``/``left_record``/``right_record`` are ExportIR records
    (or ``None`` when export was unavailable or the declaration was not
    found).  No record, no promotion: the verdict is
    ``kernel-checked-statement``.  See the module docstring for scopes.
    """
    if check_record is None:
        return _kernel_verdict(
            "elaborated type export unavailable/failed"
            + (f" ({export_detail})" if export_detail else "")
            + "; kernel-checked statement only, no promotion")
    type_tree = check_record.get("type_tree")
    if not isinstance(type_tree, list):
        return _kernel_verdict("exported check record has no type tree")

    # Peel interleaved ∀/∃ binders.  ∃ is an application of Exists to a
    # lambda; its binder domain is the Exists type argument.
    binders = []  # dicts: kind pi/exists, binder_info, type_tree
    body = type_tree
    while True:
        if isinstance(body, list) and len(body) == 4 and body[0] == "pi":
            binders.append({"kind": "pi", "binder_info": body[1],
                            "type_tree": body[2]})
            body = body[3]
            continue
        head, args = _tree_spine(body)
        const = _tree_const(head)
        if const is not None and const[0] == "Exists" and len(args) == 2 \
                and isinstance(args[1], list) and len(args[1]) == 4 \
                and args[1][0] == "lam":
            binders.append({"kind": "exists", "binder_info": args[1][1],
                            "type_tree": args[0]})
            body = args[1][3]
            continue
        break
    n_binders = len(binders)

    # Conclusion shape.
    head, args = _tree_spine(body)
    const = _tree_const(head)
    head_name = const[0] if const else None
    shape = sides = eq_type = None
    positive = negative = None
    if head_name == "Iff" and len(args) == 2:
        shape, sides = "iff", args
    elif head_name == "Eq" and len(args) == 3:
        shape, eq_type, sides = "eq", args[0], args[1:]
    elif head_name == "And" and len(args) == 2:
        neg = [i for i, side in enumerate(args)
               if (lambda h, a: _tree_const(h) is not None
                   and _tree_const(h)[0] == "Not" and len(a) == 1)
               (*_tree_spine(side))]
        if len(neg) == 1:
            shape = "separating-instance"
            negative = _tree_spine(args[neg[0]])[1][0]
            positive = args[1 - neg[0]]
            sides = [positive, negative]
        else:
            shape, sides = "and", args
    if shape is None:
        return _kernel_verdict(
            f"elaborated conclusion head {head_name!r} is not an "
            "Iff/Eq/And relating the pair")

    # Caller kind must agree with the elaborated conclusion family.
    kind_shapes = {"rfl": {"eq"}, "iff": {"iff"},
                   "propositional": {"eq"}, "separating":
                   {"separating-instance"},
                   "conditional": {"iff", "eq", "and", "separating-instance"}}
    if shape not in kind_shapes.get(kind, set()):
        return _kernel_verdict(
            f"elaborated conclusion shape {shape!r} does not match claimed "
            f"kind {kind!r}", shape=shape)

    # Both sides must apply exactly the two declarations.
    side_info = []
    for side in sides:
        side_head, side_args = _tree_spine(side)
        side_const = _tree_const(side_head)
        if side_const is None:
            return _kernel_verdict(
                "elaborated conclusion side is not an application of a "
                "named declaration", shape=shape)
        side_info.append({"name": side_const[0], "universes": side_const[1],
                          "arguments": side_args})
    names = [s["name"] for s in side_info]
    wanted = {_normalize_decl_name(left), _normalize_decl_name(right)}
    if set(names) != wanted or (left != right and names[0] == names[1]):
        return _kernel_verdict(
            f"elaborated conclusion heads {names} are not the candidate "
            f"pair {left} / {right}", shape=shape)
    if left_record is None or right_record is None:
        missing = left if left_record is None else right
        return _kernel_verdict(
            f"candidate declaration {missing} not found in exported "
            "environment; telescope unknown, no promotion", shape=shape)
    telescopes = {}
    for name, record in ((left, left_record), (right, right_record)):
        tele, _result = _peel_pi(record.get("type_tree"))
        telescopes[_normalize_decl_name(name)] = tele
    # Order sides as (left, right) for argument/universe recording; for a
    # separating instance keep positive/negative identity in the witness.
    by_name = {s["name"]: s for s in side_info}
    left_side = by_name[_normalize_decl_name(left)]
    right_side = by_name[_normalize_decl_name(right)] \
        if left != right else side_info[1]
    left_args, right_args = left_side["arguments"], right_side["arguments"]
    left_universes = left_side["universes"]
    right_universes = right_side["universes"]
    tele_left = telescopes[_normalize_decl_name(left)]
    tele_right = telescopes[_normalize_decl_name(right)]

    def verdict(scope, detail, cls, promoted, unconditional, **kw):
        return ElaboratedVerdict(
            scope=scope, shape=shape, detail=detail, cls=cls,
            edge_promoted=promoted,
            unconditional_edge_promoted=unconditional,
            arguments=left_args, right_arguments=right_args,
            left_universes=left_universes, right_universes=right_universes,
            binders=binder_records, **kw)

    # Binder roles: a pi binder occurring in the conclusion arguments is
    # (part of) the argument substitution; one occurring nowhere is a
    # hypothesis.  In a separating statement every pi binder is a
    # universal/hypothesis binder (no witness instance is recorded by a
    # ∀), while ∃ binders are witness binders.
    conclusion_trees = list(left_args) + list(right_args) \
        + ([eq_type] if eq_type is not None else [])
    binder_records = []
    hypotheses = []
    vacuous = False
    for pos, binder in enumerate(binders):
        index = n_binders - 1 - pos  # de Bruijn index in the body
        occurs = any(_occurs_bvar(tree, index) for tree in conclusion_trees)
        if binder["kind"] == "exists":
            role = "witness"
        elif shape == "separating-instance":
            role = "universal"
        elif occurs:
            role = "argument"
        else:
            role = "hypothesis"
        is_vacuous = _is_vacuous_type(binder["type_tree"]) and (
            role in ("hypothesis", "universal", "witness"))
        vacuous = vacuous or is_vacuous
        record = {
            "binder_index": pos, "binder_kind": binder["kind"],
            "binder_info": binder["binder_info"],
            "binder_info_name": _BINDER_INFO_NAMES.get(
                binder["binder_info"], str(binder["binder_info"])),
            "type_tree": binder["type_tree"], "role": role,
            "vacuous": is_vacuous,
        }
        binder_records.append(record)
        if role in ("hypothesis", "universal"):
            hypotheses.append(record)

    witness = None
    if shape == "separating-instance":
        witness = {
            "positive": names[0], "negative": names[1],
            "arguments": left_args,
            "existential_binders": [r for r in binder_records
                                    if r["role"] == "witness"],
            "concrete_instance": not any(
                r["role"] == "witness" for r in binder_records),
        }

    if vacuous:
        return verdict(
            "vacuous-no-promotion",
            "elaborated statement is vacuous under a False/Empty "
            "hypothesis/witness binder; it establishes no relation "
            "between the declarations",
            "vacuous-no-promotion", False, False,
            hypotheses=hypotheses, witness=witness, vacuous_hypothesis=True)

    if any(b["kind"] == "exists" for b in binders) \
            and shape != "separating-instance":
        return _kernel_verdict(
            "existential binder in a non-separating statement records no "
            "instance in the elaborated type; no promotion", shape=shape)

    # Argument agreement.
    if len(left_args) != len(right_args):
        return _kernel_verdict(
            f"argument arity mismatch ({len(left_args)} vs "
            f"{len(right_args)}); declarations are not applied to "
            "identical arguments", shape=shape)
    if len(left_args) > len(tele_left) or len(right_args) > len(tele_right):
        return _kernel_verdict(
            "conclusion applies a declaration beyond its exported "
            "telescope", shape=shape)
    differing = [i for i, (a, b) in enumerate(zip(left_args, right_args))
                 if a != b]
    differing_implicit = [
        i for i in differing
        if i < len(tele_left) and i < len(tele_right)
        and tele_left[i][0] != 0 and tele_right[i][0] != 0]
    if differing and differing != differing_implicit:
        return _kernel_verdict(
            f"explicit arguments differ at positions {differing}; not an "
            "agreement/separation on identical arguments", shape=shape)
    universes_differ = left_universes != right_universes

    # Conditional: hypothesis/universal binders present.  Promoted only as
    # the conditional relation, with elaborated hypotheses recorded.
    if hypotheses:
        return verdict(
            "conditional-equivalence",
            "proved only under the recorded elaborated hypotheses; "
            "promoted as a conditional relation only, never unconditional",
            "conditional", True, False, hypotheses=hypotheses,
            witness=witness,
            differing_implicit_positions=differing_implicit)
    if kind == "conditional":
        return _kernel_verdict(
            "conditional check has no elaborated hypothesis binder; "
            "kind/shape mismatch", shape=shape)
    if shape == "and":
        return _kernel_verdict(
            "conjunction of both declarations is not an equivalence or "
            "separation contract", shape=shape)

    # Separating witness: ∃ binders and/or a concrete instance, identical
    # explicit arguments, no pi binder (handled above as conditional).
    if shape == "separating-instance":
        if differing_implicit or universes_differ:
            return verdict(
                "specialized-agreement",
                "separating body at differing implicit arguments or "
                "universe instantiations; scope preserved, no separation "
                "promotion for the declarations as such",
                "specialized-agreement", False, False, witness=witness,
                differing_implicit_positions=differing_implicit)
        return verdict(
            "separating-witness",
            "separating instance/witness replayed on identical arguments; "
            "negative edge licensed at the recorded instance",
            "verified-separating-counterexample", True, True,
            witness=witness)

    # Generated rfl: Eq between the declarations themselves.
    if kind == "rfl":
        if binders or left_args or right_args or universes_differ:
            return _kernel_verdict(
                "generated rfl check elaborated to an unexpected shape; "
                "no promotion", shape=shape)
        # The candidate hint is untrusted. Structural identity requires
        # the exported definitions themselves, including types/universes.
        same_body = (
            isinstance(left_record.get("body_tree"), list)
            and left_record["body_tree"] == right_record.get("body_tree")
            and left_record.get("type_tree") == right_record.get("type_tree")
            and len(left_record.get("level_params", []))
            == len(right_record.get("level_params", [])))
        return verdict(
            "declaration-wide-definitional",
            "rfl replayed between the declarations themselves at "
            "identical universe instantiations",
            "exact-structural" if same_body else "kernel-definitional",
            True, True)

    # Full-domain logical equivalence: binders are exactly the telescope,
    # applied identically and in order, binder types matching both
    # telescopes at the heads' universe instantiations.  The empty
    # telescope (Prop declarations, or an Eq between the declarations
    # themselves) is full-domain with no binders/arguments.
    arg_binder_positions = [
        n_binders - 1 - arg[1]
        if isinstance(arg, list) and len(arg) == 2 and arg[0] == "v"
        and isinstance(arg[1], int) and 0 <= arg[1] < n_binders else None
        for arg in left_args]
    full_domain = (
        not differing and not universes_differ
        and len(left_args) == len(tele_left) == len(tele_right)
        and n_binders == len(left_args)
        and arg_binder_positions == list(range(n_binders))
        and all(binders[pos]["type_tree"]
                == _subst_levels(tele_left[pos][1], left_universes)
                == _subst_levels(tele_right[pos][1], right_universes)
                for pos in range(n_binders)))
    declaration_eq = (shape == "eq" and not binders and not left_args
                      and not differing and not universes_differ)
    if full_domain or declaration_eq:
        cls = "proved-logical-iff" if shape == "iff" \
            else "proved-propositional"
        detail = ("binders are exactly the declaration telescope applied "
                  "identically to both heads at identical universe "
                  "instantiations" if full_domain else
                  "Eq between the declarations themselves at identical "
                  "universe instantiations")
        return verdict("full-domain-logical-equivalence", detail, cls,
                       True, True)

    reasons = []
    if differing_implicit:
        reasons.append(f"implicit/instance arguments differ at positions "
                       f"{differing_implicit}")
    if universes_differ:
        reasons.append("universe instantiations on the two heads differ")
    if len(left_args) != len(tele_left) or len(right_args) != len(tele_right):
        reasons.append("partial application of the declaration telescope")
    elif arg_binder_positions != list(range(n_binders)) \
            or n_binders != len(left_args):
        reasons.append("arguments are concrete/substituted/permuted/"
                       "diagonal rather than exactly the telescope binders")
    else:
        reasons.append("binder types do not match the declaration "
                       "telescopes at the recorded universe instantiations")
    return verdict(
        "specialized-agreement",
        "agreement only at the recorded specialization (" +
        "; ".join(reasons) + "); not a declaration equivalence",
        "specialized-agreement", False, False,
        differing_implicit_positions=differing_implicit)


@dataclass
class CheckSpec:
    """One attempted check for a pair.

    ``kind='rfl'`` needs nothing else.  Other kinds need an explicit
    single-line ``statement`` (a Lean Prop whose elaborated type must
    match the claimed edge contract, see
    ``classify_elaborated_contract``) and a
    ``proof_term``; ``owner`` names the theorem that owns the evidence
    (defaults to the proof term when it is a plain name, else to the
    generated check theorem).  ``conditional`` additionally requires
    ``hypotheses``: the undischarged assumptions, recorded on the row.
    """
    kind: str = "rfl"
    statement: str | None = None
    proof_term: str | None = None
    owner: str | None = None
    hypotheses: tuple = ()

    @classmethod
    def from_dict(cls, d):
        if isinstance(d, str):
            return cls(kind=d)
        return cls(kind=d.get("kind", "rfl"), statement=d.get("statement"),
                   proof_term=d.get("proof_term"), owner=d.get("owner"),
                   hypotheses=tuple(d.get("hypotheses") or ()))


@dataclass
class CandidatePair:
    left: str
    right: str
    universe_count: int = 0
    left_universe_count: int | None = None
    right_universe_count: int | None = None
    same_body: bool | None = None  # extractor's body-tree verdict, if known
    checks: tuple = ()             # empty means a single rfl check

    @classmethod
    def from_dict(cls, d):
        checks = tuple(CheckSpec.from_dict(c) for c in d.get("checks") or ())
        if not checks and d.get("check"):
            checks = (CheckSpec.from_dict(d["check"]),)
        return cls(left=d["left"], right=d["right"],
                   universe_count=d.get("universe_count", 0),
                   left_universe_count=d.get("left_universe_count"),
                   right_universe_count=d.get("right_universe_count"),
                   same_body=d.get("same_body"), checks=checks)

    def check_specs(self):
        return self.checks or (CheckSpec(kind="rfl"),)

    def universe_counts(self):
        left = self.universe_count if self.left_universe_count is None \
            else self.left_universe_count
        right = self.universe_count if self.right_universe_count is None \
            else self.right_universe_count
        return left, right


@dataclass
class LeanEnv:
    """The recorded checking environment.  ``preamble`` is trusted caller
    Lean code placed after the imports (e.g. synthetic definitions); it is
    hashed into the partial environment fingerprint (``env_digest``; see
    ``compute_env_digest``) and scanned for admissions."""
    lean_bin: str | None = None
    imports: tuple = ()
    lean_path: tuple = ()        # extra LEAN_PATH entries, prepended
    workdir: str | Path = "."
    preamble: str = ""
    timeout: float = 600.0
    # Elaborated-type exporter (fm/lean/AlephIR/ExportIR.lean).  None locates it
    # relative to this package; a missing/failing exporter demotes every
    # proved attempt to kernel-checked-statement (no promotion).
    export_ir_path: str | Path | None = None

    def resolved_lean(self):
        if self.lean_bin:
            return self.lean_bin
        env = os.environ.get("ALEPH_IR_LEAN")
        if env:
            return env
        if Path(DEFAULT_LEAN).exists():
            return DEFAULT_LEAN
        found = shutil.which("lean")
        if not found:
            raise RuntimeError("no Lean binary found (set lean_bin/ALEPH_IR_LEAN)")
        return found

    def effective_lean_path(self):
        entries = [str(p) for p in self.lean_path]
        existing = os.environ.get("LEAN_PATH", "")
        if existing:
            entries += existing.split(os.pathsep)
        return entries

    def subprocess_env(self):
        env = dict(os.environ)
        entries = self.effective_lean_path()
        if entries:
            env["LEAN_PATH"] = os.pathsep.join(entries)
        return env


class CleanRecompileFailure(RuntimeError):
    """The survivor batch failed its clean recompile.

    This is a compiler failure. It is not a mathematical inequivalence.
    """

    def __init__(self, message, *, checked_log="", toolchain="",
                 env_digest="", env_manifest=None):
        super().__init__(message)
        self.checked_log = checked_log
        self.toolchain = toolchain
        self.env_digest = env_digest
        self.env_manifest = env_manifest or {}


@dataclass
class VerifyResult:
    rows: list
    toolchain: str
    env_digest: str
    trial_log: str = ""
    checked_log: str = ""
    workdir: str = ""
    env_manifest: dict = field(default_factory=dict)
    # Per-batch receipts. ``to_json`` stays the row list.
    batch_reports: list = field(default_factory=list)

    @property
    def env_partial_fingerprint(self):
        """``env_digest`` under its honest name: a partial replay
        fingerprint, prohibited as a provenance binding."""
        return self.env_digest

    @property
    def counts(self):
        out = {c: 0 for c in CLASSES}
        for row in self.rows:
            out[row["class"]] += 1
        return out

    def to_json(self):
        return json.dumps(self.rows, indent=2, ensure_ascii=False) + "\n"


def _run_lean(env, args, cwd):
    return subprocess.run([env.resolved_lean(), *args], cwd=cwd,
                          env=env.subprocess_env(), stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True,
                          timeout=env.timeout)


def _toolchain_relation_label(version_line):
    match = re.search(r"version\s+(\d+\.\d+\.\d+)", version_line)
    if not match:
        return "toolchain-unknown"
    found = match.group(1)
    if found == PILOT_TOOLCHAIN_VERSION:
        return "toolchain-matched"
    def _parse(v):
        return tuple(int(p) for p in v.split("."))
    return TOOLCHAIN_LABEL if _parse(found) > _parse(PILOT_TOOLCHAIN_VERSION) else "toolchain-older"


def toolchain_string(env):
    proc = _run_lean(env, ["--version"], cwd=None)
    if proc.returncode != 0:
        raise RuntimeError(f"lean --version failed: {proc.stdout[:500]}")
    version = proc.stdout.strip().splitlines()[0]
    return f"{version} [{_toolchain_relation_label(version)}]"


def _sha256_file(path):
    digest = hashlib.sha256()
    size = 0
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
            size += len(chunk)
    return digest.hexdigest(), size


def _file_record(path):
    """{path, sha256, size} for a file, or a recorded miss (never guessed)."""
    if path is None:
        return None
    path = Path(path)
    try:
        sha, size = _sha256_file(path)
    except OSError as exc:
        return {"path": str(path), "sha256": None, "size": None,
                "error": f"{type(exc).__name__}: {exc}"}
    return {"path": str(path), "sha256": sha, "size": size}


def _module_components(module):
    """Split a module name on dots outside «quoted» components.

    ``Aleph.«0.2.1.3.0.FiniteReportWidth»`` is two components; the file is
    ``Aleph/0.2.1.3.0.FiniteReportWidth.olean``.
    """
    parts, current, quoted = [], "", False
    for char in module:
        if char == "«":
            quoted = True
            continue
        if char == "»":
            quoted = False
            continue
        if char == "." and not quoted:
            parts.append(current)
            current = ""
            continue
        current += char
    parts.append(current)
    return parts


def _module_relpath(module, suffix):
    return Path("/".join(_module_components(module)) + suffix)


def _parse_source_imports(source_path):
    """Import declarations from a module source header, or None.

    Reads only the header region (copyright block comments, ``module`` /
    ``prelude`` lines, then ``[public|private] import`` lines) and stops
    at the first other line.  Used solely to discover the transitive
    module closure; the source is hashed into the manifest but its
    correspondence with the resolved ``.olean`` is not verified (a stale
    source could misstate the closure -- recorded as a gap).
    """
    try:
        text = Path(source_path).read_text(errors="replace")
    except OSError:
        return None
    imports, in_comment = [], False
    for line in text.splitlines():
        stripped = line.strip()
        if in_comment:
            if "-/" in stripped:
                in_comment = False
            continue
        if stripped.startswith("/-"):
            if "-/" not in stripped[2:]:
                in_comment = True
            continue
        if not stripped or stripped.startswith("--"):
            continue
        if stripped in ("module", "prelude"):
            continue
        match = re.fullmatch(
            r"(?:public\s+|private\s+)?import\s+(.+)", stripped)
        if match:
            for name in match.group(1).split():
                if _NAME_RE.fullmatch(name):
                    imports.append(name)
            continue
        break
    return imports


def _resolve_under(roots, relpath):
    """First existing file for relpath under roots, with its root."""
    for root in roots:
        candidate = Path(root) / relpath
        if candidate.is_file():
            return candidate, Path(root)
    return None, None


def compute_env_digest(env, toolchain):
    """Partial replay fingerprint + manifest for the checking environment.

    Returns ``(digest, manifest)``.  The digest is a *partial*
    fingerprint (``ENV_FINGERPRINT_KIND``) and is **prohibited** as a
    provenance binding (``ENV_PROVENANCE_BINDING_USE``): completeness
    cannot be guaranteed, and the manifest says exactly where it stops.

    What is bound into the digest:

    * toolchain string and the compiler executable's resolved path,
      real path, size, and SHA-256 of its contents;
    * the preamble hash and check namespace;
    * the working directory (the subprocess cwd for checks; relative
      ``LEAN_PATH`` entries resolve against it -- note the cwd itself is
      *not* a Lean search root unless listed in ``LEAN_PATH``, verified
      against Lean 4.35.0), the process cwd, the effective ``LEAN_PATH``
      value, recorded ``LEAN_*``/loader environment variables, and the
      ordered search roots actually used for resolution (``LEAN_PATH``
      entries, then the compiler library directory derived from the
      executable path);
    * for every direct import, the implicit ``Init`` prelude, and their
      transitive closure as discovered from module sources: resolved
      artifact path, SHA-256 and size of the ``.olean`` and of any
      ``.ilean`` / ``.olean.private`` / ``.olean.server`` companions,
      plus the source path/hash used for closure discovery.

    Known gaps, recorded in ``manifest["completeness"]["gaps"]``:
    shared libraries the executable loads are not hashed; environment
    variables outside the recorded subset are not captured;
    elaboration-time IO (plugins, ``initialize``, file reads by macros
    in imported modules or the preamble) is not captured; the implicit
    ``Init`` prelude artifact is hashed but its own transitive closure
    is not enumerated (import ``Init`` explicitly to enumerate it, at
    the cost of hashing the whole prelude); modules whose source cannot
    be located contribute their artifact but not their transitive
    imports; a located source is not verified to be the source the
    ``.olean`` was built from; if the executable is a shim (e.g. elan)
    the derived library directory may not exist and library modules may
    be unresolved.  Unresolved modules are listed, never guessed.
    """
    lean_bin = env.resolved_lean()
    lean_real = os.path.realpath(lean_bin)
    workdir = Path(env.workdir)
    cwd = (workdir if workdir.is_absolute()
           else Path.cwd() / workdir).resolve()
    lean_path_entries = env.effective_lean_path()
    lean_path_value = os.pathsep.join(lean_path_entries)

    def resolve_entry(entry):
        path = Path(entry)
        return path.resolve() if path.is_absolute() else (cwd / path).resolve()

    search_roots = [{"origin": f"LEAN_PATH[{i}]", "entry": entry,
                     "resolved": str(resolve_entry(entry))}
                    for i, entry in enumerate(lean_path_entries)]
    libdir = Path(lean_real).parent.parent / "lib" / "lean"
    libdir_exists = libdir.is_dir()
    if not libdir_exists:
        try:
            proc = _run_lean(env, ["--print-libdir"], cwd=None)
            if proc.returncode == 0:
                candidate = Path(proc.stdout.strip().splitlines()[0])
                if candidate.is_dir():
                    libdir = candidate
                    libdir_exists = True
        except (OSError, subprocess.SubprocessError, IndexError):
            pass
    if libdir_exists:
        search_roots.append({"origin": "compiler-libdir", "entry": None,
                             "resolved": str(libdir)})
    artifact_roots = [Path(r["resolved"]) for r in search_roots]

    src_entries = [e for e in os.environ.get("LEAN_SRC_PATH", "").split(os.pathsep)
                   if e]
    prefix = libdir.parent.parent if libdir_exists else Path(lean_real).parent.parent
    source_roots = [resolve_entry(e) for e in src_entries]
    for candidate in (prefix / "src" / "lean", prefix / "src" / "lean" / "lake"):
        if candidate.is_dir():
            source_roots.append(candidate)

    direct = list(env.imports)
    # Every generated check file also loads the Init prelude implicitly,
    # unless Init is already a direct import (then it is expanded).
    queue = [(module, True, False) for module in direct]
    if "Init" not in direct:
        queue.append(("Init", False, True))
    artifacts, seen, gaps = [], set(), []
    while queue:
        module, is_direct, is_implicit = queue.pop(0)
        if module in seen:
            continue
        seen.add(module)
        olean, olean_root = _resolve_under(
            artifact_roots, _module_relpath(module, ".olean"))
        record = {
            "module": module,
            "direct": is_direct,
            "implicit_prelude": is_implicit,
            "resolved_path": str(olean) if olean else None,
            "sha256": None,
            "size": None,
            "companions": {},
            "source_path": None,
            "source_sha256": None,
            "transitive_discovery": None,
            "imports_found": [],
        }
        if olean is None:
            record["transitive_discovery"] = "unresolved"
            gaps.append(f"module {module} not resolved under the recorded "
                        "search roots; its artifact and transitive imports "
                        "are not bound")
        else:
            file_rec = _file_record(olean)
            record["sha256"], record["size"] = file_rec["sha256"], file_rec["size"]
            for suffix in (".ilean", ".olean.private", ".olean.server"):
                companion = Path(str(olean)[:-len(".olean")] + suffix)
                if companion.is_file():
                    record["companions"][suffix] = _file_record(companion)
        if is_implicit:
            record["transitive_discovery"] = "not-expanded-implicit-prelude"
        else:
            roots = ([olean_root] if olean_root else []) + source_roots \
                + artifact_roots + [cwd]
            source, _ = _resolve_under(roots, _module_relpath(module, ".lean"))
            if source is None:
                record["transitive_discovery"] = "source-unavailable"
                gaps.append(f"module {module}: no source located, so its "
                            "transitive imports are not enumerated (the "
                            ".olean itself is hashed)")
            else:
                source_rec = _file_record(source)
                record["source_path"] = str(source)
                record["source_sha256"] = source_rec["sha256"]
                found = _parse_source_imports(source)
                if found is None:
                    record["transitive_discovery"] = "source-unreadable"
                else:
                    record["transitive_discovery"] = "source"
                    record["imports_found"] = found
                    for dep in found:
                        if dep not in seen:
                            queue.append((dep, False, False))
        artifacts.append(record)
    artifacts.sort(key=lambda r: r["module"])
    unresolved = [r["module"] for r in artifacts if r["resolved_path"] is None]

    exe_record = _file_record(lean_real)
    if exe_record["sha256"] is None:
        gaps.append("compiler executable contents could not be hashed")
    if not libdir_exists:
        gaps.append(f"compiler library directory {libdir} does not exist "
                    "(shim executable?); library modules may be unresolved")
    gaps.extend([
        "shared libraries loaded by the compiler executable are not hashed",
        "environment variables outside the recorded subset are not captured",
        "elaboration-time IO (plugins, initialize blocks, macro file reads "
        "in imported modules or the preamble) is not captured",
        "the implicit Init prelude artifact is hashed but its transitive "
        "closure is not enumerated unless Init is imported explicitly",
        "a located module source is not verified to be the source its "
        ".olean was built from; it is used only to discover transitive imports",
    ])
    recorded_env = {k: os.environ[k] for k in sorted(os.environ)
                    if k.startswith("LEAN_")
                    or k in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH",
                             "DYLD_FALLBACK_LIBRARY_PATH")}
    manifest = {
        "schema": "aleph_ir.env_fingerprint/v2",
        "fingerprint_kind": ENV_FINGERPRINT_KIND,
        "provenance_binding_use": ENV_PROVENANCE_BINDING_USE,
        "completeness": {"complete": False, "gaps": gaps},
        "toolchain": toolchain,
        "lean_bin": lean_bin,
        "lean_executable": {"path": lean_bin, "realpath": lean_real,
                            "sha256": exe_record["sha256"],
                            "size": exe_record["size"]},
        "cwd": str(cwd),
        "process_cwd": str(Path.cwd()),
        "lean_path": lean_path_entries,
        "lean_path_value": lean_path_value,
        "recorded_env": recorded_env,
        "search_roots": search_roots,
        "source_roots": [str(r) for r in source_roots],
        "imports": direct,
        "import_artifacts": {
            r["module"]: r["sha256"] for r in artifacts if r["direct"]},
        "artifacts": artifacts,
        "unresolved_modules": unresolved,
        "preamble_sha256": hashlib.sha256(env.preamble.encode()).hexdigest(),
        "namespace": NAMESPACE,
    }
    canonical = json.dumps(manifest, sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(canonical.encode()).hexdigest(), manifest


def _validate_pair(pair):
    validate_name(pair.left, "left name")
    validate_name(pair.right, "right name")
    left_u, right_u = pair.universe_counts()
    universe_names(left_u)
    universe_names(right_u)
    for spec in pair.check_specs():
        if spec.kind not in CHECK_KINDS:
            raise ValueError(f"unknown check kind: {spec.kind!r}")
        if spec.owner is not None:
            validate_name(spec.owner, "owner name")
        if spec.kind == "rfl":
            continue
        if spec.statement is None or spec.proof_term is None:
            raise ValueError(
                f"{spec.kind} check for {pair.left} / {pair.right} needs "
                "an explicit statement and proof_term")
        _validate_code_fragment(spec.statement, "statement")
        _validate_code_fragment(spec.proof_term, "proof_term")
        # No name-mention validation: whether the statement is about this
        # pair in the claimed relation is decided on its elaborated type
        # by classify_elaborated_contract at classification time.  A proved
        # statement that does not validate is specialized/vacuous/
        # kernel-checked-statement evidence, never a promoted edge --
        # it is data, not a malformed candidate.
        if spec.kind == "conditional":
            if not spec.hypotheses:
                raise ValueError("conditional check needs recorded hypotheses")
            for hyp in spec.hypotheses:
                _validate_code_fragment(hyp, "hypothesis")


def _attempt_line(pair, spec, theorem_name):
    """The single-line generated theorem, or (None, reason) if not generable."""
    if spec.kind == "rfl":
        left_u, right_u = pair.universe_counts()
        if left_u != right_u:
            return None, (f"universe-count mismatch ({left_u} vs {right_u}); "
                          "no rfl check generated")
        return (f"theorem {theorem_name} : {explicit_ref(pair.left, left_u)}"
                f" = {explicit_ref(pair.right, right_u)} := rfl"), None
    return (f"theorem {theorem_name} : {spec.statement.strip()}"
            f" := {spec.proof_term.strip()}"), None


def _header(env):
    lines = [f"import {validate_name(m, 'import module')}" for m in env.imports]
    if env.preamble:
        if _FORBIDDEN_TOKENS.search(env.preamble):
            raise ValueError("preamble contains a forbidden token "
                             "(sorry/admit/native_decide/axiom)")
        lines.append(env.preamble.rstrip("\n"))
    max_u = 3  # pilot header declares u v w; extend only if a pair needs more
    lines.append(f"namespace {NAMESPACE}")
    lines.append("universe " + " ".join(universe_names(max_u)))
    return "\n".join(lines) + "\n", max_u


def _parse_axioms(log, theorem_names):
    """Map generated theorem name -> axiom list from #print axioms output."""
    axioms = {}
    pattern = re.compile(
        r"'(?P<name>[^']+)' (?:does not depend on any axioms|"
        r"depends on axioms: \[(?P<list>[^\]]*)\])", re.DOTALL)
    for match in pattern.finditer(log):
        name = match.group("name")
        raw = match.group("list")
        axioms[name] = [] if raw is None else [
            a.strip() for a in raw.replace("\n", " ").split(",") if a.strip()]
    missing = [n for n in theorem_names if f"{NAMESPACE}.{n}" not in axioms]
    if missing:
        raise RuntimeError(f"axiom audit missing for {missing}; log: {log[:500]}")
    return {n: axioms[f"{NAMESPACE}.{n}"] for n in theorem_names}


def _export_elaborated(env, workdir, names):
    """Export elaborated records for ``names`` from ``Checked.olean``.

    Returns ``(records, status, detail)``: ``records`` maps each requested
    name to its ExportIR record or ``None`` (not found); ``status`` is
    ``"ok"``, ``"unavailable"`` (exporter file missing), or ``"failed"``
    (nonzero exit/timeout/unparseable output).  Any non-ok status demotes
    promotion to kernel-checked-statement in the caller -- elaborated
    validation is mandatory, the surface prefilter never substitutes.
    Artifacts: ``elaborated_export.jsonl`` / ``elaborated_export.log`` in
    the workdir.
    """
    if env.export_ir_path is not None:
        export_path = Path(env.export_ir_path)
    else:
        export_path = Path(__file__).resolve().parents[4] \
            / "fm" / "lean" / "AlephIR" / "ExportIR.lean"
    if not export_path.is_file():
        return {}, "unavailable", f"ExportIR exporter not found at {export_path}"
    lean_bin = env.resolved_lean()
    sub_env = env.subprocess_env()
    lean_path = [str(Path(workdir).resolve())] \
        + env.effective_lean_path()
    sub_env["LEAN_PATH"] = os.pathsep.join(lean_path)
    lean_dir = Path(lean_bin).resolve().parent
    sysroot = lean_dir.parent
    if (sysroot / "lib" / "lean").is_dir():
        sub_env["LEAN_SYSROOT"] = str(sysroot)
    sub_env["PATH"] = str(lean_dir) + os.pathsep + sub_env.get("PATH", "")
    cmd = [lean_bin, "--run", str(export_path), "--env-query",
           "--module", "Checked"]
    for name in names:
        cmd += ["--decl", name]
    try:
        proc = subprocess.run(cmd, cwd=workdir, env=sub_env,
                              stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, text=True,
                              timeout=env.timeout)
    except (OSError, subprocess.TimeoutExpired) as exc:
        return {}, "failed", f"elaborated export did not run: {exc}"
    (Path(workdir) / "elaborated_export.jsonl").write_text(proc.stdout)
    (Path(workdir) / "elaborated_export.log").write_text(proc.stderr)
    if proc.returncode != 0:
        return {}, "failed", ("elaborated export exited "
                              f"{proc.returncode}: "
                              f"{(proc.stderr or proc.stdout)[:500]}")
    records = {}
    try:
        for line in proc.stdout.splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            records[row["requested_name"]] = \
                row["record"] if row.get("found") else None
    except (ValueError, KeyError, TypeError) as exc:
        return {}, "failed", f"elaborated export output unparseable: {exc}"
    for name in names:
        records.setdefault(name, None)
    return records, "ok", ""


def _verify_pairs_once(pairs, env=None, out_path=None):
    """Generate, batch-compile, clean-recompile, and classify candidate pairs.

    ``pairs``: iterable of ``CandidatePair`` or dicts.  Returns a
    ``VerifyResult`` whose rows match the ``checked_edge`` schema fields.
    Malformed candidates (unsafe names, missing statements) raise
    ``ValueError``.  A broken header or an error outside the generated
    lines raises ``RuntimeError``.  A clean-recompile failure raises
    ``CleanRecompileFailure`` and records no positive evidence.  A failed proof
    attempt is data, not an exception: the pair is ``unresolved``.  A
    proved statement whose elaborated type does not validate its claimed
    edge contract (``classify_elaborated_contract``) is likewise data:
    ``specialized-agreement`` / ``vacuous-no-promotion`` /
    ``kernel-checked-statement`` with ``edge_promoted=False`` (conditional
    scope promotes only as the conditional relation).  If elaborated
    export is unavailable or fails, nothing promotes.
    """
    env = env or LeanEnv()
    pairs = [p if isinstance(p, CandidatePair) else CandidatePair.from_dict(p)
             for p in pairs]
    for pair in pairs:
        _validate_pair(pair)
    toolchain = toolchain_string(env)
    env_digest, env_payload = compute_env_digest(env, toolchain)
    workdir = Path(env.workdir)
    workdir.mkdir(parents=True, exist_ok=True)

    # Header universe declaration must cover every pair's explicit params.
    header, _ = _header(env)
    needed_u = max([3] + [max(p.universe_counts()) for p in pairs])
    if needed_u > 3:
        header = header.replace(
            "universe " + " ".join(universe_names(3)),
            "universe " + " ".join(universe_names(needed_u)))

    attempts = []  # dicts: pair_idx, spec, theorem, line_text, status, detail
    for pair_idx, pair in enumerate(pairs):
        for spec in pair.check_specs():
            theorem = f"check{len(attempts)}"
            line_text, reason = _attempt_line(pair, spec, theorem)
            attempts.append({
                "pair_idx": pair_idx, "spec": spec, "theorem": theorem,
                "line_text": line_text,
                "status": "not-generated" if line_text is None else "pending",
                "detail": reason or "",
                # Surface parser: prefilter only, never promotion authority.
                "surface": classify_statement_contract(
                    spec.kind, spec.statement, pair.left, pair.right,
                    spec.hypotheses),
                "verdict": None,
            })

    generated = [a for a in attempts if a["line_text"] is not None]
    trial_log = ""
    if generated:
        trial_text = header + "".join(a["line_text"] + "\n" for a in generated) \
            + f"end {NAMESPACE}\n"
        (workdir / "Trial.lean").write_text(trial_text)
        proc = _run_lean(env, ["Trial.lean"], cwd=workdir)
        trial_log = proc.stdout
        (workdir / "trial.log").write_text(trial_log)
        header_lines = header.count("\n")
        failed = set()
        for match in re.finditer(r"Trial\.lean:(\d+):\d+: error", trial_log):
            idx = int(match.group(1)) - header_lines - 1
            if not 0 <= idx < len(generated):
                raise RuntimeError(
                    "Lean error outside generated check lines (broken "
                    f"imports/preamble?): {trial_log[:1000]}")
            failed.add(idx)
        if proc.returncode != 0 and not failed:
            raise RuntimeError(f"Trial.lean failed without attributable "
                               f"errors: {trial_log[:1000]}")
        for idx, attempt in enumerate(generated):
            attempt["status"] = "failed" if idx in failed else "survived-trial"

    survivors = [a for a in generated if a["status"] == "survived-trial"]
    checked_log = ""
    axiom_map = {}
    if survivors:
        checked_text = header + "".join(a["line_text"] + "\n" for a in survivors) \
            + "".join(f"#print axioms {a['theorem']}\n" for a in survivors) \
            + f"end {NAMESPACE}\n"
        (workdir / "Checked.lean").write_text(checked_text)
        proc = _run_lean(env, ["-o", "Checked.olean", "Checked.lean"],
                         cwd=workdir)
        checked_log = proc.stdout
        (workdir / "checked.log").write_text(checked_log)
        if proc.returncode != 0:
            raise CleanRecompileFailure(
                "clean recompile of survivors failed; no "
                f"positive evidence recorded: {checked_log[:1000]}",
                checked_log=checked_log, toolchain=toolchain,
                env_digest=env_digest, env_manifest=env_payload)
        axiom_map = _parse_axioms(checked_log, [a["theorem"] for a in survivors])
        for attempt in survivors:
            attempt["axioms"] = axiom_map[attempt["theorem"]]
            if "sorryAx" in attempt["axioms"]:
                attempt["status"] = "rejected-sorryAx"
                attempt["detail"] = ("axiom audit contains sorryAx; admitted "
                                     "proof is not evidence")
            else:
                attempt["status"] = "proved"

    # Elaborated contract validation: export survivors' elaborated types
    # plus candidate declaration telescopes from Checked.olean.  Export
    # failure demotes every proved attempt to kernel-checked-statement.
    proved = [a for a in attempts if a["status"] == "proved"]
    export_status, export_detail = "not-run", ""
    if proved:
        names = []
        for attempt in proved:
            pair = pairs[attempt["pair_idx"]]
            for name in (f"{NAMESPACE}.{attempt['theorem']}",
                         pair.left, pair.right):
                if name not in names:
                    names.append(name)
        records, export_status, export_detail = _export_elaborated(
            env, workdir, names)
        for attempt in proved:
            pair = pairs[attempt["pair_idx"]]
            attempt["verdict"] = classify_elaborated_contract(
                attempt["spec"].kind, pair.left, pair.right,
                pair.same_body,
                records.get(f"{NAMESPACE}.{attempt['theorem']}"),
                records.get(pair.left), records.get(pair.right),
                export_detail=export_detail
                if export_status != "ok" else "")
            check_record = records.get(f"{NAMESPACE}.{attempt['theorem']}")
            if check_record is not None:
                attempt["verdict"].proposition_tree = \
                    check_record.get("type_tree")

    rows = []
    for pair_idx, pair in enumerate(pairs):
        pair_attempts = [a for a in attempts if a["pair_idx"] == pair_idx]
        # Strongest proved attempt wins (elaborated scope rank, then
        # supplied order); demoted attempts are retained as evidence and
        # never block a later validated one.
        proved_attempts = [a for a in pair_attempts
                           if a["status"] == "proved"]
        shown = max(proved_attempts,
                    key=lambda a: _SCOPE_RANK[a["verdict"].scope],
                    default=None)
        # max() keeps the first maximal element: supplied order breaks ties.
        verdict = shown["verdict"] if shown is not None else None
        attempt_rows = [{
            "kind": a["spec"].kind,
            "theorem": f"{NAMESPACE}.{a['theorem']}",
            "status": a["status"],
            "detail": a["detail"],
            "statement": a["spec"].statement,
            "proof_term": a["spec"].proof_term,
            "hypotheses": list(a["spec"].hypotheses),
            "axioms": a.get("axioms"),
            "statement_evidence": ("kernel-checked-statement"
                                   if a["status"] == "proved" else None),
            # Elaborated contract (promotion authority).
            "contract_validated": bool(a["verdict"]
                                       and a["verdict"].edge_promoted),
            "contract_shape": a["verdict"].shape if a["verdict"] else None,
            "contract_detail": a["verdict"].detail if a["verdict"] else None,
            "scope": a["verdict"].scope if a["verdict"] else None,
            "class": a["verdict"].cls if a["verdict"] else None,
            "relation": a["verdict"].cls if a["verdict"] else None,
            "edge_promoted": bool(a["verdict"]
                                  and a["verdict"].edge_promoted),
            "unconditional_edge_promoted": bool(
                a["verdict"] and a["verdict"].unconditional_edge_promoted),
            "elaborated_contract": (a["verdict"].to_dict()
                                    if a["verdict"] else None),
            "elaborated_export_status": export_status
                if a["status"] == "proved" else None,
            # Surface parser prefilter (recorded, not gating).
            "surface_prefilter": {
                "validated": a["surface"].validated,
                "shape": a["surface"].shape,
                "detail": a["surface"].detail,
            },
        } for a in pair_attempts]
        if shown is None:
            cls, proof, owner, axioms, hypotheses = \
                "unresolved", None, None, [], []
            note = ("no check replayed successfully; unresolved is not "
                    "inequivalence -- only a verified separating instance "
                    "licenses a negative edge")
        else:
            spec = shown["spec"]
            cls = verdict.cls
            proof = shown["line_text"]
            if spec.owner:
                owner = spec.owner
            elif spec.proof_term and _NAME_RE.fullmatch(spec.proof_term.strip()):
                owner = spec.proof_term.strip()
            else:
                owner = f"{NAMESPACE}.{shown['theorem']}"
            axioms = shown["axioms"]
            hypotheses = list(spec.hypotheses)
            note = {
                "exact-structural": "same body tree and rfl replayed; "
                                    "elaborated type is declaration-wide",
                "kernel-definitional": "rfl replayed despite "
                                       "different/unknown body trees; "
                                       "elaborated type is declaration-wide",
                "proved-logical-iff": "iff proof replayed and elaborated "
                                      "type validates full-domain logical "
                                      "equivalence",
                "proved-propositional": "Eq proof replayed and elaborated "
                                        "type validates full-domain "
                                        "equivalence",
                "conditional": "proved only under the recorded elaborated "
                               "hypotheses; promoted as a conditional "
                               "relation only, not discharged",
                "verified-separating-counterexample":
                    "separating witness replayed and elaborated type "
                    "validates the separating contract; negative edge "
                    "licensed at the recorded instance",
                "specialized-agreement":
                    "statement kernel-checked, but agreement is only at "
                    "the recorded specialization; edge not promoted as a "
                    "declaration equivalence",
                "vacuous-no-promotion":
                    "statement kernel-checked but vacuous under a "
                    "False/Empty hypothesis; edge not promoted",
                "kernel-checked-statement":
                    "statement kernel-checked as stated, but "
                    + verdict.detail + "; edge unresolved, not promoted",
            }[cls]
        rows.append({
            # shared evidence schema (aleph_ir.schemas); class/toolchain
            # below remain the verbatim fine-grained record
            "schema_version": (_schemas.EVIDENCE_SCHEMA_VERSION
                               if _schemas else 1),
            "evidence": (_schemas.CLASS_TO_EVIDENCE.get(cls, "UNRESOLVED")
                         if _schemas else "UNRESOLVED"),
            "toolchain_version": (_schemas.normalize_toolchain(toolchain)
                                  if _schemas else None),
            "left": pair.left,
            "right": pair.right,
            "class": cls,
            "proof": proof,
            "owner": owner,
            "axioms": axioms,
            "toolchain": toolchain,
            "env_digest": env_digest,
            # partial fingerprint labelling: env_digest must not be used
            # as a provenance binding (see compute_env_digest)
            "env_partial_fingerprint": env_digest,
            "env_fingerprint_kind": ENV_FINGERPRINT_KIND,
            "env_provenance_binding_use": ENV_PROVENANCE_BINDING_USE,
            "env_unresolved_modules": env_payload["unresolved_modules"],
            # kernel-checked statement vs validated elaborated contract
            "statement_evidence": ("kernel-checked-statement"
                                   if shown is not None else None),
            "validated_edge_contract": (verdict.shape
                                        if verdict and verdict.edge_promoted
                                        else None),
            "edge_promoted": bool(verdict and verdict.edge_promoted),
            "unconditional_edge_promoted": bool(
                verdict and verdict.unconditional_edge_promoted),
            "scope": verdict.scope if verdict else None,
            "elaborated_contract": verdict.to_dict() if verdict else None,
            "elaborated_hypotheses": verdict.hypotheses if verdict else [],
            "elaborated_arguments": verdict.arguments if verdict else [],
            "elaborated_right_arguments": (verdict.right_arguments
                                           if verdict else []),
            "specialized_arguments": (verdict.arguments
                                      if verdict and verdict.scope
                                      == "specialized-agreement" else None),
            "separating_witness": verdict.witness if verdict else None,
            "vacuous_hypothesis": bool(verdict
                                       and verdict.vacuous_hypothesis),
            "left_universes": verdict.left_universes if verdict else [],
            "right_universes": verdict.right_universes if verdict else [],
            "differing_implicit_positions": (
                verdict.differing_implicit_positions if verdict else []),
            "elaborated_export_status": export_status if shown else None,
            "elaborated_export_detail": export_detail if shown else "",
            "surface_prefilter": ({
                "validated": shown["surface"].validated,
                "shape": shown["surface"].shape,
                "detail": shown["surface"].detail,
            } if shown else None),
            # Shared evidence-schema v2 aliases (aleph_ir.schemas):
            # proposition as written/generated, contract = elaborated
            # scope, substitution = recorded specialization.
            "proposition": (shown["spec"].statement if shown
                            and shown["spec"].statement else
                            (f"{explicit_ref(pair.left, pair.universe_counts()[0])}"
                             f" = {explicit_ref(pair.right, pair.universe_counts()[1])}"
                             if shown else None)),
            "elaborated_proposition_tree": (verdict.proposition_tree
                                            if verdict else None),
            "contract": verdict.scope if verdict else None,
            "substitution": ({
                "arguments": verdict.arguments,
                "right_arguments": verdict.right_arguments,
                "left_universes": verdict.left_universes,
                "right_universes": verdict.right_universes,
                "differing_implicit_positions":
                    verdict.differing_implicit_positions,
            } if verdict else None),
            # checked_edge index aliases + attempt-level detail
            "relation": cls,
            "theorem_name": (f"{NAMESPACE}.{shown['theorem']}"
                             if shown else ""),
            "environment": env_digest,
            "hypotheses": hypotheses,
            "same_body": cls == "exact-structural",
            "claimed_same_body": pair.same_body,
            "universe_count": pair.universe_counts()[0]
                if pair.universe_counts()[0] == pair.universe_counts()[1]
                else list(pair.universe_counts()),
            "imports": list(env.imports),
            "lean_path": env.effective_lean_path(),
            "attempts": attempt_rows,
            "note": note,
        })

    result = VerifyResult(rows=rows, toolchain=toolchain,
                          env_digest=env_digest, trial_log=trial_log,
                          checked_log=checked_log, workdir=str(workdir),
                          env_manifest=env_payload)
    if out_path is not None:
        Path(out_path).write_text(result.to_json())
    return result


def _class_counts(rows):
    counts = {}
    for row in rows:
        key = row["class"]
        counts[key] = counts.get(key, 0) + 1
    return counts


def _persist_batch_receipt(workdir, rows):
    """Write the batch receipt before another replay starts.

    ``row_count`` stays. ``rows`` keeps each pair outcome after the
    temporary workdir is left behind.
    """
    payload = {"row_count": len(rows), "classes": _class_counts(rows),
               "rows": rows}
    path = Path(workdir) / "batch_receipt.json"
    path.write_text(json.dumps(payload, sort_keys=True, default=str) + "\n",
                    encoding="utf-8", newline="\n")
    return path


def _unresolved_failure_rows(pairs, *, note, toolchain, env_digest):
    schema_version = _schemas.EVIDENCE_SCHEMA_VERSION if _schemas else 2
    toolchain_version = (_schemas.normalize_toolchain(toolchain)
                         if _schemas else None)
    rows = []
    for pair in pairs:
        rows.append({
            "schema_version": schema_version,
            "evidence": "UNRESOLVED",
            "toolchain_version": toolchain_version,
            "left": pair.left,
            "right": pair.right,
            "class": "unresolved",
            "relation": "unresolved",
            "edge_promoted": False,
            "unconditional_edge_promoted": False,
            "inequivalence": False,
            "proof": None,
            "owner": None,
            "axioms": [],
            "hypotheses": [],
            "attempts": [],
            "statement_evidence": None,
            "note": note,
            "toolchain": toolchain,
            "env_digest": env_digest,
            "env_partial_fingerprint": env_digest,
            "env_fingerprint_kind": ENV_FINGERPRINT_KIND,
            "env_provenance_binding_use": ENV_PROVENANCE_BINDING_USE,
            "same_body": False,
            "claimed_same_body": pair.same_body,
        })
    return rows


def _failure_result(pairs, *, note, outcome, workdir, toolchain="",
                    env_digest="", env_manifest=None, checked_log=""):
    rows = _unresolved_failure_rows(
        pairs, note=note, toolchain=toolchain, env_digest=env_digest)
    report = {
        "workdir": str(workdir),
        "pair_count": len(rows),
        "classes": _class_counts(rows) if rows else {},
        "outcome": outcome,
        "inequivalence": False,
        "persisted": False,
    }
    path = Path(workdir)
    if path.is_dir():
        (path / "failure_receipt.json").write_text(
            json.dumps({"row_count": len(rows), "rows": rows,
                        "checked_log": checked_log, "outcome": outcome},
                       sort_keys=True, default=str) + "\n",
            encoding="utf-8", newline="\n")
    return VerifyResult(rows=rows, toolchain=toolchain, env_digest=env_digest,
                        checked_log=checked_log, workdir=str(workdir),
                        env_manifest=env_manifest or {},
                        batch_reports=[report])


def _merge_verify(parts, out_path):
    rows = []
    reports = []
    toolchain = ""
    env_digest = ""
    manifest = {}
    trial = []
    checked = []
    workdir = ""
    for part in parts:
        rows.extend(part.rows)
        reports.extend(part.batch_reports)
        if not toolchain and part.toolchain:
            toolchain = part.toolchain
        if not env_digest and part.env_digest:
            env_digest = part.env_digest
        if not manifest and part.env_manifest:
            manifest = part.env_manifest
        if not workdir and part.workdir:
            workdir = part.workdir
        if part.trial_log:
            trial.append(part.trial_log)
        if part.checked_log:
            checked.append(part.checked_log)
    result = VerifyResult(
        rows=rows, toolchain=toolchain, env_digest=env_digest,
        trial_log="\n".join(trial), checked_log="\n".join(checked),
        workdir=workdir, env_manifest=manifest, batch_reports=reports)
    if out_path is not None:
        Path(out_path).write_text(result.to_json())
    return result


_ISOLATED_NOTE = (
    "clean recompile failed; a compiler error is not mathematical "
    "inequivalence")
_BUDGET_NOTE = (
    "recovery budget exhausted before the clean-recompile failure was "
    "isolated; a compiler error remains unresolved and is not "
    "mathematical inequivalence")
_NEVER_REPLAYED_NOTE = (
    "recovery budget exhausted; these pairs were not replayed; "
    "this is not a clean-recompile failure and not mathematical inequivalence")
_TIMEOUT_NOTE = (
    "lean timed out; the pair stays unresolved and this is not "
    "mathematical inequivalence")


def _recover_chunk(pairs, env, workdir, state):
    """Replay one chunk. On clean-recompile failure, split.

    ``state['used']`` counts replay calls. A chunk that is never replayed
    stays unresolved and is not promoted.
    """
    workdir = Path(workdir)
    if state["used"] >= state["budget"]:
        return _failure_result(
            pairs, note=_NEVER_REPLAYED_NOTE, outcome="budget-exhausted",
            workdir=workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    replay_env = replace(env, workdir=workdir)
    state["used"] += 1
    try:
        result = _verify_pairs_once(pairs, env=replay_env, out_path=None)
    except subprocess.TimeoutExpired:
        return _failure_result(
            pairs, note=_TIMEOUT_NOTE, outcome="timeout", workdir=workdir)
    except CleanRecompileFailure as exc:
        if len(pairs) <= 1 or state["used"] >= state["budget"]:
            outcome = ("clean-recompile-isolated" if len(pairs) <= 1
                       else "budget-exhausted")
            note = _ISOLATED_NOTE if len(pairs) <= 1 else _BUDGET_NOTE
            detail = str(exc).strip()
            if detail:
                note = f"{note} {detail}"
            return _failure_result(
                pairs, note=note, outcome=outcome, workdir=workdir,
                toolchain=exc.toolchain, env_digest=exc.env_digest,
                env_manifest=exc.env_manifest, checked_log=exc.checked_log)
        mid = len(pairs) // 2
        left_dir = workdir / f"split-{state['split']}"
        state["split"] += 1
        right_dir = workdir / f"split-{state['split']}"
        state["split"] += 1
        left = _recover_chunk(pairs[:mid], env, left_dir, state)
        right = _recover_chunk(pairs[mid:], env, right_dir, state)
        return _merge_verify([left, right], out_path=None)
    _persist_batch_receipt(workdir, result.rows)
    result.batch_reports = list(result.batch_reports) + [{
        "workdir": str(workdir),
        "pair_count": len(result.rows),
        "classes": _class_counts(result.rows),
        "outcome": "persisted",
        "inequivalence": False,
        "persisted": True,
    }]
    return result


def verify_pairs(pairs, env=None, out_path=None, *, batch_size=None,
                 recovery_budget=8):
    """Replay pairs in bounded batches and keep successful siblings.

    One successful chunk still writes ``Trial.lean`` and ``Checked.lean``
    in ``env.workdir``. Splits and extra batches use their own directories.
    ``recovery_budget`` is the number of replay calls. Budget exhaustion
    leaves the remaining pairs unresolved.
    """
    env = env or LeanEnv()
    pairs = [p if isinstance(p, CandidatePair) else CandidatePair.from_dict(p)
             for p in pairs]
    for pair in pairs:
        _validate_pair(pair)
    if isinstance(recovery_budget, bool) or not isinstance(recovery_budget, int) \
            or recovery_budget < 0:
        raise ValueError(
            f"recovery_budget must be an int >= 0, got {recovery_budget!r}")
    if batch_size is not None and (
            isinstance(batch_size, bool) or not isinstance(batch_size, int)
            or batch_size < 1):
        raise ValueError(f"batch_size must be an int >= 1 or None, got {batch_size!r}")
    if not pairs:
        return _verify_pairs_once(pairs, env=env, out_path=out_path)
    if batch_size is None:
        chunks = [pairs]
    else:
        chunks = [pairs[i:i + batch_size]
                  for i in range(0, len(pairs), batch_size)]
    state = {"used": 0, "budget": recovery_budget, "split": 0}
    root = Path(env.workdir)
    multi = len(chunks) > 1
    parts = []
    for index, chunk in enumerate(chunks):
        dest = root / f"batch-{index}" if multi else root
        parts.append(_recover_chunk(chunk, env, dest, state))
    return _merge_verify(parts, out_path)


def historical_315_replay(search_root=None):
    """Look for the historical 315-pair input. Do not invent it."""
    package_root = Path(__file__).resolve().parents[2]
    root = Path(search_root) if search_root is not None else package_root
    relative = (
        Path("receipts") / "candidates-315.json",
        Path("pilot") / "evidence" / "candidates-315.json",
        Path("receipts") / "cross_corpus_structural_compression.md",
    )
    searched = [str(root / name) for name in relative]
    candidate_files = [root / relative[0], root / relative[1]]
    available = any(path.is_file() for path in candidate_files)
    return {
        "available": available,
        "replay": "not-run" if available else "unavailable",
        "searched": searched,
        "pairs": None,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Replay Lean checks for candidate pairs; emit "
                    "checked_edge JSON rows. AuthorityEffect: None.")
    parser.add_argument("candidates", help="JSON list of candidate pair dicts")
    parser.add_argument("--lean", default=None, help="path to lean binary")
    parser.add_argument("--import", dest="imports", action="append", default=[],
                        help="module to import (repeatable)")
    parser.add_argument("--lean-path", action="append", default=[],
                        help="extra LEAN_PATH entry (repeatable)")
    parser.add_argument("--workdir", default=".",
                        help="scratch dir for Trial.lean/Checked.lean/logs")
    parser.add_argument("--out", default=None, help="write JSON rows here")
    parser.add_argument("--batch-size", type=int, default=None,
                        help="pairs per replay directory")
    parser.add_argument("--recovery-budget", type=int, default=8,
                        help="maximum replay calls before the remainder stays unresolved")
    parser.add_argument("--env-manifest-out", default=None,
                        help="write the partial environment fingerprint "
                             "manifest JSON here")
    args = parser.parse_args(argv)
    pairs = json.loads(Path(args.candidates).read_text())
    env = LeanEnv(lean_bin=args.lean, imports=tuple(args.imports),
                  lean_path=tuple(args.lean_path), workdir=args.workdir)
    result = verify_pairs(pairs, env=env, out_path=args.out,
                          batch_size=args.batch_size,
                          recovery_budget=args.recovery_budget)
    if args.env_manifest_out:
        Path(args.env_manifest_out).write_text(
            json.dumps(result.env_manifest, indent=2, ensure_ascii=False)
            + "\n")
    print(json.dumps({"counts": result.counts, "toolchain": result.toolchain,
                      "env_digest": result.env_digest,
                      "env_partial_fingerprint": result.env_digest,
                      "env_fingerprint_kind": ENV_FINGERPRINT_KIND,
                      "env_provenance_binding_use":
                          ENV_PROVENANCE_BINDING_USE,
                      "env_unresolved_modules":
                          (result.env_manifest or {}).get(
                              "unresolved_modules"),
                      "unresolved": result.counts["unresolved"]}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
