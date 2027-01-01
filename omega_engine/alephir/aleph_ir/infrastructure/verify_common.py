"""Verifier shared vocabulary (infrastructure). Layer: infrastructure. Owns CheckSpec, CandidatePair, LeanEnv, VerifyResult and the class/scope constants for the verify_* family. Defines records only; runs no checker and promotes nothing.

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
from . import executables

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


SCOPES = (
    "declaration-wide-definitional",
    "full-domain-logical-equivalence",
    "specialized-agreement",
    "conditional-equivalence",
    "separating-witness",
    "vacuous-no-promotion",
    "kernel-checked-statement",
)


_SCOPE_RANK = {
    "declaration-wide-definitional": 5,
    "full-domain-logical-equivalence": 5,
    "separating-witness": 5,
    "conditional-equivalence": 4,
    "specialized-agreement": 3,
    "vacuous-no-promotion": 2,
    "kernel-checked-statement": 1,
}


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


DEFAULT_LEAN = str(executables.tool_path(executables.default_elan_bindir(), "lean"))


PILOT_TOOLCHAIN_VERSION = "4.33.0"


TOOLCHAIN_LABEL = "toolchain-upgraded"


_KEYWORDS = frozenset({
    "theorem", "def", "axiom", "import", "namespace", "end", "universe",
    "variable", "open", "section", "sorry", "admit", "example", "instance",
    "structure", "class", "inductive", "abbrev", "opaque", "private",
    "protected", "partial", "unsafe", "macro", "syntax", "elab", "where",
    "match", "fun", "let", "have", "show", "by", "do", "return", "if",
    "then", "else", "forall", "exists",
})


# Lean 4.35 `isLetterLike` and `isSubScriptAlnum` (Init/Meta/Defs.lean).
# λ, Π and Σ are notation, not letters, and stay excluded.
_LETTERLIKE = (r"\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
               r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
               r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f")
_SUBSCRIPT = r"\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"


_IDENT = (rf"[A-Za-z_{_LETTERLIKE}]"
          rf"[A-Za-z0-9_'!?{_LETTERLIKE}{_SUBSCRIPT}]*")


_QUOTED = r"«[^»\s#;]+»"


_NAME_RE = re.compile(rf"(?:{_IDENT}|{_QUOTED})(?:\.(?:{_IDENT}|{_QUOTED}))*")


_FORBIDDEN_TOKENS = re.compile(
    r"(?<![A-Za-z0-9_'.])(?:sorry|admit|native_decide|axiom)(?![A-Za-z0-9_'])")


# Command-level and metaprogramming syntax a candidate fragment may not
# carry (review F01).  A fragment is spliced into one generated theorem line;
# these words could end that command and start another (``@[command_elab]``
# to replace ``#print axioms``, ``set_option debug.skipKernelTC``) or run
# code that logs text (``run_tac``, ``by_elab``).  ``#`` and ``;`` are
# refused separately.
_FRAGMENT_COMMAND_TOKENS = re.compile(
    r"@\[|(?<![A-Za-z0-9_'.])(?:"
    r"theorem|lemma|def|abbrev|instance|example|opaque|structure|class|"
    r"inductive|coinductive|mutual|namespace|section|end|universe|variable|"
    r"import|export|attribute|deriving|macro|macro_rules|syntax|elab|"
    r"elab_rules|notation|infix|infixl|infixr|prefix|postfix|"
    r"declare_syntax_cat|initialize|builtin_initialize|set_option|"
    r"run_cmd|run_elab|run_meta|run_tac|by_elab|unsafe|private|protected|"
    r"noncomputable|partial|implemented_by|extern"
    r")(?![A-Za-z0-9_'])")


_UNIVERSE_NAMES = ("u", "v", "w")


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


_BINDER_INFO_NAMES = {0: "default", 1: "implicit", 2: "strict-implicit",
                      3: "instance-implicit"}


# Vacuity heads.  ``PEmpty`` is universe polymorphic: it is recognised
# whatever its universe arguments (``PEmpty.{1}``, ``PEmpty.{u+1}``).
_VACUOUS_HYPOTHESIS_HEADS = frozenset({"False", "Empty", "PEmpty"})

# Vacuity authority (review F03).  Detection is head matching only: no
# inhabitation procedure is attempted, so "not detected" never means
# "nonvacuous".  Nonvacuity is established only when every binder's type is
# a sort or a bare constant from this closed list of inhabited types.
VACUITY_DETECTED = "detected-vacuous"
NONVACUITY_ESTABLISHED = "established-nonvacuous"
NONVACUITY_NOT_ESTABLISHED = "nonvacuity-not-established"
_INHABITED_BINDER_HEADS = frozenset(
    {"Nat", "Int", "Bool", "Unit", "PUnit", "True", "String"})


# Standard mathematical verification policy: the only axioms a replayed proof
# may depend on (transitively, as reported by Lean's ``#print axioms``).
# Anything else -- ``sorryAx``, ``Lean.ofReduceBool``, ``Lean.trustCompiler``,
# ``decide +native`` auxiliary axioms, any custom axiom -- is kernel-checked
# but not policy-checked, and never promotes.  Do not enlarge silently; a
# different policy needs its own name and an explicit caller.
STANDARD_AXIOM_POLICY_NAME = "standard-mathematical"
STANDARD_AXIOM_POLICY = frozenset({"propext", "Quot.sound", "Classical.choice"})


# Lean options for every replay compile: warnings are errors (a `sorry`
# warning, a deprecation, a linter-reported problem cannot pass), except the
# unused-variable style linter, which reports binder names, not evidence.
REPLAY_LEAN_OPTIONS = ("-DwarningAsError=true",
                       "-Dlinter.unusedVariables=false")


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
    request_id: str | None = None  # caller's request digest, copied to the row

    @classmethod
    def from_dict(cls, d):
        checks = tuple(CheckSpec.from_dict(c) for c in d.get("checks") or ())
        if not checks and d.get("check"):
            checks = (CheckSpec.from_dict(d["check"]),)
        request_id = d.get("request_id")
        if request_id is not None and not isinstance(request_id, str):
            raise ValueError(f"request_id must be a string, got {request_id!r}")
        return cls(left=d["left"], right=d["right"],
                   universe_count=d.get("universe_count", 0),
                   left_universe_count=d.get("left_universe_count"),
                   right_universe_count=d.get("right_universe_count"),
                   same_body=d.get("same_body"), checks=checks,
                   request_id=request_id)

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
        found = shutil.which(executables.exe_filename("lean"))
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
