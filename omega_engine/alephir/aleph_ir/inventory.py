"""Incremental source inventory: streaming walk, digests, resume/invalidate.

Design target ~185k files: os.walk generator, one file in memory at a time,
state in SQLite, bounded batches. Classification: ok | missing |
unsupported | unscanned (known but not yet processed in this pass).
Pinned toolchain (what the source declares) and checked toolchain (what we
actually ran) are distinct fields; mismatch => unsupported, never silently ok.

Scan separates discovery, immediate invalidation, and bounded reprocessing:
  pass 1 (discovery): walk every source under the root, record
    path/digest/module/imports in a temp table. Discovery always covers
    the whole root -- ``batch`` never limits it -- so a scan that returns
    holds a complete snapshot for that root. A scan that cannot complete
    discovery (root missing/not a directory, walk or read error) raises
    before touching stored records, so unscanned paths are never falsely
    deleted. (The snapshot is not atomic against concurrent mutation of
    the tree during the walk; each digest is as read.)
  pass 2 (immediate invalidation + deletion reconciliation, unbounded):
    every discovered record whose resume key mismatches the current
    environment is demoted in the stored record at once -- classification
    ``unscanned``, ``stale=True`` with a ``stale_reason``, compile and
    extraction statuses reset -- however small ``batch`` is. Previously
    known paths absent from the complete snapshot become ``missing`` /
    stale (deleted sources are never retained as valid, with or without
    an explicit ``expected`` list). New paths beyond the batch get an
    ``unscanned``/stale placeholder record. This pass commits before
    reprocessing, so a crash during reprocessing cannot resurrect stale
    evidence as current.
  pass 3 (bounded reprocessing): at most ``batch`` pending records are
    (re)classified this pass, clearing ``stale``; call again to converge.
    ``batch`` bounds only this pass (and the compile/extraction work it
    gates), never invalidation or reconciliation.

The inventory DB is scoped to one root, identified by ``root_id`` (hash of
the canonical root path) on each record. Deletion reconciliation applies
only to absent records of the scanned root (legacy records without a
``root_id`` are treated as in scope); absent records from another root
are out of scope and left untouched for the index layer to distinguish
by ``root_id``. Do not share one DB across roots: paths are root-relative.

The scan root is the tree that is walked. The Lean module root may be an
ancestor of that tree. Module identity is the path from the module root,
with each directory and the filename stem as one component. A stem that
contains ``.`` stays one component (``Aleph/0.8.1.0.0.FiniteReportIR.lean``
is ``Aleph.«0.8.1.0.0.FiniteReportIR»``). ``package`` is resume-key
metadata. It is not a module prefix. ``component_boundary.display`` still
joins component text and drops quoting; closure lookup does not use that
display. An import is resolved only when exactly one discovered ``.lean``
file has that identity. A unique path suffix is not a match. Ambiguous,
external, missing, and unsupported imports leave the closure incomplete.
``closure_certificate`` is empty unless ``closure_status`` is ``complete``.
Acyclic resolved imports use a memoized fingerprint
``h(v) = H(dep-fp/v1, s(v), sort{(u, h(u))})``. The version is part of
the preimage and is stored on ``closure_digest_version``. Completeness
is ``closure_status``, not a bit hidden in the digest. Cycles are not
given that acyclic formula.

Import facts are syntactic header extraction (``IMPORT_PARSER_VERSION``),
not elaborator verification: classification ``ok`` means inventoried,
not compiled, and a recorded import means the header grammar names the
module.  Any import-parse anomaly makes the closure incomplete.
A parser-version change is a resume-key mismatch, so records parsed
under an older grammar reprocess once instead of resuming on stale facts.

Resume key: a stored record is skipped only if ALL of source sha256,
repository revision, package, pinned toolchain, checked toolchain, parsed
imports, import closure digest, module, and root match the current scan,
its classification is terminal (ok|unsupported), and it is not stale.
Any difference invalidates as in pass 2. In particular a toolchain change
or a dependency source change (which changes importers' closure digests)
never leaves a stale ok, and reverting the environment before
reprocessing does not silently restore ok -- the record stays stale
until pass 3 reclassifies it. Demoted/missing records retain their last
known module/digest/imports so the index layer can invalidate derived
evidence; inventory itself is standalone and does not touch the index.
"""
from __future__ import annotations
import argparse, hashlib, json, os, re, sqlite3, sys, time
from dataclasses import dataclass, field, asdict, fields
from typing import Iterator, Optional

# A module-name component is either a plain identifier or a quoted
# identifier «...» (Lean allows e.g. import Aleph.«foo-bar»).  A plain
# component starts with a letter/underscore (not a digit or apostrophe:
# ``import Foo.123`` and ``import Foo.'Bar`` are Lean parse errors) and
# may end in ?/! suffixes (``import Foo?`` names module ``Foo?``).
_COMPONENT = r"(?:«[^»\n]+»|[^\W\d][\w']*[?!]*)"
_MODULE_NAME = re.compile(_COMPONENT + r"(?:\." + _COMPONENT + r")*")
_TERMINAL = ("ok", "unsupported")

@dataclass
class SourceRecord:
    path: str                      # relative to root
    repo_revision: str = ""
    git_blob: str = ""             # sha1 blob id, as git computes it
    sha256: str = ""
    package: str = ""
    module: str = ""
    pinned_toolchain: str = ""
    checked_toolchain: str = ""
    imports: list = field(default_factory=list)  # Lean-file targets only
    import_modifiers: dict = field(default_factory=dict)
    non_lean_imports: list = field(default_factory=list)
    import_parse_anomalies: int = 0
    import_parser_version: str = ""  # grammar that produced the facts above
    import_closure_digest: str = ""   # invalidation fingerprint, not a certificate
    closure_certificate: str = ""     # fingerprint only when closure_status is complete
    closure_status: str = ""          # complete | incomplete
    closure_digest_version: str = ""  # meaning of import_closure_digest
    closure_incomplete_reasons: list = field(default_factory=list)
    compile_status: str = "not_attempted"     # ok|failed|not_attempted
    extraction_status: str = "not_attempted"  # ok|failed|not_attempted
    extraction_provenance: str = ""   # refused | exploratory | verified | ""
    verified_provenance: bool = False
    coverage_stage: str = ""          # per declaration, not per module sibling
    classification: str = "unscanned"         # ok|missing|unsupported|unscanned
    size: int = 0
    root_id: str = ""              # scope: hash of canonical root path
    # Derived-evidence status for the index layer: stale=True means the
    # record (and anything derived from it) must not be treated as
    # current -- pending reprocessing, deleted/missing, or unprocessed.
    stale: bool = False
    stale_reason: str = ""         # e.g. deleted, resume_key_mismatch:...

def git_blob_digest(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

_PLAIN_COMPONENT = re.compile(r"[\w']+\Z")

def inventory_path(relpath: str) -> str:
    """Stored source identity. An OS separator is not a second path."""
    return os.path.normpath(relpath).replace("\\", "/")


def components_from_relpath(relpath: str) -> tuple:
    """Path components of a module file. Dots inside a filename stay in
    that component. Only a trailing ``.lean`` suffix is removed."""
    norm = relpath.replace("\\", "/")
    if norm.endswith(".lean"):
        norm = norm[:-5]
    return tuple(part for part in norm.split("/") if part not in ("", "."))

def module_components(name: str) -> tuple:
    """Split a Lean module name on dots outside «quoted» components.

    ``A.«B.C»`` is ``("A", "B.C")``. ``A.B.C`` is ``("A", "B", "C")``.
    Optional quotes around a plain identifier are not a separate component.
    """
    parts, current, quoted = [], [], False
    for char in name:
        if char == "«" and not quoted:
            quoted = True
            continue
        if char == "»" and quoted:
            quoted = False
            continue
        if char == "." and not quoted:
            if current:
                parts.append("".join(current))
            current = []
            continue
        current.append(char)
    if current:
        parts.append("".join(current))
    return tuple(parts)

def display_module(components: tuple) -> str:
    """Canonical display. Plain identifiers stay bare. Any other component
    is quoted, so the display parses back to the same components."""
    shown = []
    for part in components:
        if _PLAIN_COMPONENT.fullmatch(part):
            shown.append(part)
        else:
            shown.append("«" + part + "»")
    return ".".join(shown)

def module_of(relpath: str) -> str:
    """Module display for a path relative to the Lean module root."""
    return display_module(components_from_relpath(relpath))

# Syntactic header extraction only: this parser mirrors Lean 4.35 header
# grammar (checked against the toolchain), it does not elaborate, resolve
# names, or verify that a file compiles.  Bump on any grammar change so
# stored records reprocess instead of resuming on stale parse facts.
IMPORT_PARSER_VERSION = "import-parser/v3"

# Command keywords that legitimately end a Lean header.  An unknown
# identifier in header position is malformed header, not a body.
# Core command starters (Lean 4.35 error messages enumerate most) plus
# common Mathlib/Std starters (lemma, irreducible_def, alias,
# declare_config_elab) and declaration modifiers that can head a body
# command (noncomputable section/def, protected/unsafe/partial def,
# scoped/local notation).  A user-defined command from an imported
# module can still head a body with an unlisted identifier; that is
# indistinguishable from malformed header text without elaboration, so
# it records an anomaly (incomplete closure) rather than guessing.
_BODY_COMMANDS = frozenset({
    "abbrev", "add_decl_doc", "alias", "axiom", "binder_predicate",
    "builtin_cbv_simproc", "builtin_dsimproc", "builtin_initialize",
    "builtin_simproc", "cbv_simproc", "class", "coinductive", "def",
    "declare_config_elab", "dsimproc", "elab", "elab_rules", "end",
    "example", "export", "grind_pattern", "inductive", "initialize",
    "instance", "irreducible_def", "lemma", "local", "macro",
    "macro_rules", "mutual", "namespace", "noncomputable", "notation",
    "opaque", "open", "partial", "protected", "scoped", "section",
    "set_option", "simproc", "structure", "syntax", "theorem",
    "unif_hint", "universe", "unsafe", "variable", "infix", "infixl",
    "infixr", "prefix", "postfix", "attribute", "where", "deriving",
})
_MODIFIERS = ("public", "private", "meta")


class _HeaderTokens:
    """Lazy Lean-ish tokenizer for header/side scanning.

    Yields ``(kind, text)`` with kind in name|doc|comment|string|punct.
    Nested block comments, line comments, quoted identifiers (comment
    markers inside ``«...»`` are text), and string/char literals with
    escapes are consumed as units, so an ``import`` inside any of them
    is never a target.  ``anomalies`` counts BOM and isolated CR (both
    rejected by Lean; CRLF is accepted), unterminated
    comment/string/quoted identifier.  Lazy: body
    text after the header is never tokenized in header mode.
    """

    def __init__(self, text: str, *, lean: bool):
        self.text = text
        self.lean = lean
        self.i = 0
        self.anomalies = 0
        self._cr_counted = False
        if text.startswith("\ufeff"):
            if lean:
                self.anomalies += 1  # Lean: expected token at BOM
            self.i = 1

    def __iter__(self):
        return self

    def __next__(self):
        text, n = self.text, len(self.text)
        i = self.i
        while i < n and text[i] in " \t\n\r\f\v":
            if text[i] == "\r" and self.lean and not self._cr_counted \
                    and not text.startswith("\r\n", i):
                # Lean 4.35 accepts CRLF (and CR inside comments and
                # strings, consumed there); isolated CR is rejected.
                self.anomalies += 1
                self._cr_counted = True
            i += 1
        if i >= n:
            self.i = i
            raise StopIteration
        ch = text[i]
        if text.startswith("--", i):
            j = text.find("\n", i)
            self.i = n if j < 0 else j
            return "comment", text[i:self.i]
        if text.startswith("/-", i):
            doc = text.startswith("/--", i) or text.startswith("/-!", i)
            depth, j = 0, i
            while j < n:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                    if not depth:
                        break
                else:
                    j += 1
            if depth:
                self.anomalies += 1  # unterminated comment
                j = n
            self.i = j
            return ("doc" if doc else "comment"), text[i:j]
        if ch == "r" and (text.startswith('r"', i)
                          or re.match(r"r#+\"", text[i:])):
            # Raw string r"..." / r#"..."#: no escapes, ends at the
            # quote plus the same number of #'s.  Without this the
            # inner quotes split it and import-shaped text leaks out.
            hashes = len(re.match(r"r(#*)\"", text[i:]).group(1))
            end = text.find('"' + "#" * hashes, i + hashes + 2)
            if end < 0:
                self.anomalies += 1  # unterminated raw string
                self.i = n
            else:
                self.i = end + hashes + 1
            return "string", text[i:self.i]
        if ch == '"':
            # Lean strings may span lines; a newline does not end one.
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n or text[j] != '"':
                self.anomalies += 1  # unterminated string
                self.i = min(j, n)
            else:
                self.i = j + 1
            return "string", text[i:self.i]
        if ch == "'" and i + 2 < n and text[i + 2] == "'" \
                and text[i + 1] not in "'\n":
            self.i = i + 3  # char literal, e.g. '/'
            return "string", text[i:self.i]
        if ch == "'" and text.startswith("'\\", i) and i + 3 < n \
                and text[i + 3] == "'":
            self.i = i + 4  # escaped char literal, e.g. '\''
            return "string", text[i:self.i]
        match = _MODULE_NAME.match(text, i)
        if match and (ch == "«" or ch.isalnum() or ch == "_"):
            # A dotted name is one token; trailing '.' is not part of it.
            self.i = match.end()
            if ch == "«" and "»" not in match.group(0):
                self.anomalies += 1
            return "name", match.group(0)
        if ch == "«":  # unterminated quoted identifier
            self.anomalies += 1
            j = text.find("\n", i)
            self.i = n if j < 0 else j
            return "punct", text[i:self.i]
        self.i = i + 1
        return "punct", ch


def parse_import_facts(text: str, *, lean_header_only: bool = True) -> tuple:
    """``(targets, modifiers, anomaly_count)`` for one source text.

    Syntactic extraction, not elaborator verification: a target means
    the header grammar names that module, not that Lean accepts the
    file (e.g. ``public import`` without ``module`` is recorded with
    its modifier; Lean's validation error is a compile-status fact).

    Header grammar (Lean 4.35): optional ``module``, optional
    ``prelude``, then imports -- each ``[public|private] [meta] import
    [all] Name`` with exactly one module name.  Whitespace (including
    newlines) and plain/line comments may separate header tokens, so
    same-line and multiline imports parse; ``import A B`` is malformed
    (``B`` is an anomaly, not a second target) and ``import all``
    alone has no target.  A doc comment (``/--``, ``/-!``), attribute,
    or command ends the header: imports after it are body text, as in
    Lean.  Malformed header tokens, BOM/isolated CR, and unterminated
    comment/string/quoted identifier each add an anomaly; targets
    already parsed are kept, and callers must treat anomaly > 0 as an
    incomplete closure (``Inventory`` does).  Modifiers are not an
    input to ``dep-fp/v1``.

    Non-Lean side files pass ``lean_header_only=False``: the whole
    text is scanned for import token sequences outside comments and
    strings, as a side record only.
    """
    found, modifiers = set(), {}
    anomalies = 0
    tokens = _HeaderTokens(text, lean=lean_header_only)
    pending = []

    def peek():
        if not pending:
            try:
                pending.append(next(tokens))
            except StopIteration:
                pending.append(None)
        return pending[0]

    def take():
        tok = peek()
        pending.clear()
        return tok

    def skip_comments():
        while True:
            tok = peek()
            if tok is not None and tok[0] == "comment":
                take()
            else:
                return tok

    def record(mods):
        """Parse ``import [all] Name``; ``import`` not yet consumed."""
        nonlocal anomalies
        take()  # import
        tok = skip_comments()
        if tok == ("name", "all"):
            take()
            mods = mods | {"all"}
            tok = skip_comments()
        if tok is None or tok[0] != "name" or tok[1] in (
                "import", "module", "prelude", "all") + _MODIFIERS \
                or tok[1] in _BODY_COMMANDS:
            anomalies += 1  # import with no module name
            return False
        take()
        found.add(tok[1])
        if mods:
            modifiers.setdefault(tok[1], set()).update(mods)
        return True

    if not lean_header_only:
        while True:
            tok = take()
            if tok is None:
                break
            if tok[0] != "name":
                continue
            mods = set()
            if tok[1] in ("public", "private"):
                mods.add(tok[1])
                tok = skip_comments()
                if tok == ("name", "meta"):
                    mods.add("meta")
                    tok = skip_comments()
            elif tok[1] == "meta":
                mods.add("meta")
                tok = skip_comments()
            if tok == ("name", "import"):
                pending.append(tok)
                record(mods)
        stored = {k: sorted(v) for k, v in modifiers.items() if v}
        return sorted(found), stored, anomalies + tokens.anomalies

    seen_module = seen_prelude = seen_import = False
    while True:
        tok = skip_comments()
        if tok is None:
            break
        kind, word = tok
        if kind == "doc":
            break  # doc comment is a command; header is over
        if kind != "name":
            if word not in ("@", "#"):
                # ';' ',' '.' unterminated «...», a string/number:
                # none of these can start a command or a header item.
                anomalies += 1
            break
        if word == "module" and not (seen_module or seen_prelude
                                     or seen_import):
            seen_module = True
            take()
            continue
        if word == "prelude" and not (seen_prelude or seen_import):
            seen_prelude = True
            take()
            continue
        mods = set()
        if word in ("public", "private"):
            mods.add(word)
            take()
            tok = skip_comments()
            if tok == ("name", "meta"):
                mods.add("meta")
                take()
                tok = skip_comments()
        elif word == "meta":
            mods.add("meta")
            take()
            tok = skip_comments()
        if tok == ("name", "import"):
            seen_import = True
            if not record(mods):
                # Recovery: a following import may still be parsed;
                # anything else ends the (malformed) header.
                nxt = skip_comments()
                if nxt == ("name", "import") or (
                        nxt is not None and nxt[0] == "name"
                        and nxt[1] in _MODIFIERS):
                    continue
                if nxt is not None and not (
                        nxt[0] == "doc" or nxt[1] in _BODY_COMMANDS
                        or nxt[0] in ("punct", "string")):
                    anomalies += 1
                break
            continue
        if mods:
            # public/private/meta not introducing an import: a body
            # command (public section, private theorem) or malformed.
            if tok is not None and tok[0] == "name" \
                    and tok[1] not in _BODY_COMMANDS:
                anomalies += 1
            break
        if word in _BODY_COMMANDS:
            break
        anomalies += 1  # unknown identifier in header position
        break
    stored = {k: sorted(v) for k, v in modifiers.items() if v}
    return sorted(found), stored, anomalies + tokens.anomalies


def parse_imports(text: str) -> list:
    """Imported module names as written, quoted components preserved.

    ``import all Foo`` contributes ``Foo``, not ``all``.
    """
    targets, _modifiers, _anomalies = parse_import_facts(text)
    return targets

def canon_module(name: str) -> str:
    """Identity key for closure lookup. This is the canonical display of
    structured components, not a flatten-and-unquote. ``A.«B.C»`` and
    ``A.B.C`` stay distinct. ``A.«B»`` and ``A.B`` are the same name.
    ``Aleph.«foo-bar»`` matches ``Aleph/foo-bar.lean``."""
    return display_module(module_components(name))

# Preimage version. A different string is a different fingerprint meaning.
DEPENDENCY_FINGERPRINT_VERSION = "dep-fp/v1"

# Artifact reuse is exploratory unless package and dependency build
# evidence are both present. Compiler version plus the immediate source
# digest never upgrades that by itself.
_ARTIFACT_PROVENANCE = ("refused", "exploratory", "verified")


def dependency_fingerprint(source_digest: str, children) -> str:
    """``h(v) = H(version, s(v), sort{(u, h(u))})``.

    ``children`` is an iterable of ``(import name, child fingerprint)``.
    The version string is inside the preimage. This is an invalidation
    fingerprint, not a certificate: callers read ``closure_status``.
    """
    lines = [DEPENDENCY_FINGERPRINT_VERSION, source_digest]
    for name, child in sorted(children, key=lambda item: (item[0], item[1])):
        lines.append(f"{name}\t{child}")
    return hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class FingerprintNode:
    """One node in a dependency graph.

    ``edges`` are ``(import_name, status, target_id or None)``.
    ``status`` is ``resolved`` only when ``target_id`` names a node.
    ``certifiable`` is false for non-Lean sources: they still receive a
    fingerprint, and their closure stays incomplete.
    """
    source_digest: str
    edges: tuple = ()
    certifiable: bool = True
    incomplete_reasons: tuple = ()  # e.g. import-parse-anomaly


@dataclass(frozen=True)
class FingerprintValue:
    fingerprint: str
    certificate: str
    status: str
    reasons: tuple


@dataclass
class FingerprintGraphResult:
    values: dict
    edge_visits: int
    node_computations: int
    unresolved_evaluations: int
    computations_per_node: dict


def _tarjan(nodes, succ):
    """Iterative strongly connected components. ``succ(node)`` is a list."""
    index = 0
    stack = []
    onstack = set()
    indices = {}
    lowlink = {}
    sccs = []
    work = []
    for start in nodes:
        if start in indices:
            continue
        indices[start] = index
        lowlink[start] = index
        index += 1
        stack.append(start)
        onstack.add(start)
        work.append((start, iter(succ(start))))
        while work:
            node, children = work[-1]
            try:
                nxt = next(children)
            except StopIteration:
                work.pop()
                if lowlink[node] == indices[node]:
                    comp = []
                    while True:
                        popped = stack.pop()
                        onstack.remove(popped)
                        comp.append(popped)
                        if popped == node:
                            break
                    sccs.append(comp)
                if work:
                    parent = work[-1][0]
                    lowlink[parent] = min(lowlink[parent], lowlink[node])
                continue
            if nxt not in indices:
                indices[nxt] = index
                lowlink[nxt] = index
                index += 1
                stack.append(nxt)
                onstack.add(nxt)
                work.append((nxt, iter(succ(nxt))))
            elif nxt in onstack:
                lowlink[node] = min(lowlink[node], indices[nxt])
    return sccs


def fingerprint_dependencies(nodes: dict) -> FingerprintGraphResult:
    """Memoized fingerprints for ``nodes``.

    Each node is computed once. Each recorded edge is visited once.
    Acyclic resolved nodes use ``dependency_fingerprint``. A non-trivial
    SCC, or a self-loop, is incomplete: its fingerprint is a versioned
    digest of every member source, not the acyclic formula. Unresolved
    imports keep their status (``ambiguous``, ``external``, ``missing``,
    ``unsupported``) and do not borrow another file's source digest.
    Identical unresolved names share one marker computation.
    """
    if not isinstance(nodes, dict):
        raise TypeError("nodes must be a dict of id -> FingerprintNode")
    for node_id, node in nodes.items():
        if not isinstance(node, FingerprintNode):
            raise TypeError(f"{node_id!r} is not a FingerprintNode")

    def resolved_targets(node_id):
        out = []
        node = nodes[node_id]
        for _name, status, target in node.edges:
            if status == "resolved" and target in nodes:
                out.append(target)
        return out

    sccs = _tarjan(list(nodes), resolved_targets)
    component_of = {}
    for idx, comp in enumerate(sccs):
        for node_id in comp:
            component_of[node_id] = idx
    internal = []
    for idx, comp in enumerate(sccs):
        members = set(comp)
        self_loop = any(
            target in members
            for node_id in comp
            for _name, status, target in nodes[node_id].edges
            if status == "resolved" and target in nodes)
        internal.append(len(comp) > 1 or self_loop)

    # Import edges between components: compute the imported side first.
    indegree = [0] * len(sccs)
    followers = [[] for _ in sccs]
    for idx, comp in enumerate(sccs):
        seen = set()
        for node_id in comp:
            for target in resolved_targets(node_id):
                other = component_of[target]
                if other != idx and other not in seen:
                    seen.add(other)
                    indegree[idx] += 1
                    followers[other].append(idx)
    ready = [idx for idx, degree in enumerate(indegree) if degree == 0]
    order = []
    while ready:
        idx = ready.pop()
        order.append(idx)
        for nxt in followers[idx]:
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                ready.append(nxt)
    if len(order) != len(sccs):
        # A missed component would hash a node before its dependency.
        raise RuntimeError("dependency component order is incomplete")

    unresolved_cache = {}
    unresolved_evaluations = 0

    def unresolved_marker(name, status):
        nonlocal unresolved_evaluations
        key = (name, status)
        if key not in unresolved_cache:
            unresolved_cache[key] = dependency_fingerprint(
                f"unresolved:{status}:{name}", ())
            unresolved_evaluations += 1
        return unresolved_cache[key]

    values = {}
    edge_visits = 0
    computations = {node_id: 0 for node_id in nodes}

    def assign(node_id, fingerprint, reasons):
        computations[node_id] += 1
        ordered = tuple(sorted(set(reasons)
                               | set(nodes[node_id].incomplete_reasons)))
        if ordered or not nodes[node_id].certifiable:
            if not nodes[node_id].certifiable and "not-certifiable" not in ordered:
                ordered = tuple(sorted(set(ordered) | {"not-certifiable"}))
            values[node_id] = FingerprintValue(
                fingerprint, "", "incomplete", ordered)
        else:
            values[node_id] = FingerprintValue(
                fingerprint, fingerprint, "complete", ())

    for idx in order:
        comp = sccs[idx]
        if internal[idx]:
            members = sorted(comp, key=lambda item: str(item))
            payload = "cycle\n" + "\n".join(
                f"{node_id}\t{nodes[node_id].source_digest}"
                for node_id in members)
            outgoing = []
            member_set = set(comp)
            for node_id in members:
                for name, status, target in nodes[node_id].edges:
                    edge_visits += 1
                    if status == "resolved" and target in member_set:
                        continue
                    if status == "resolved" and target in nodes:
                        outgoing.append((str(name), values[target].fingerprint))
                    else:
                        mark = status if status else "unresolved"
                        outgoing.append((str(name), unresolved_marker(str(name), mark)))
            fingerprint = dependency_fingerprint(payload, outgoing)
            for node_id in comp:
                assign(node_id, fingerprint, ("cycle",))
            continue
        node_id = comp[0]
        node = nodes[node_id]
        children = []
        reasons = []
        for name, status, target in node.edges:
            edge_visits += 1
            if status == "resolved" and target in nodes:
                child = values[target]
                children.append((str(name), child.fingerprint))
                if child.status != "complete":
                    reasons.append(f"dependency:{name}")
            else:
                mark = status if status else "unresolved"
                children.append((str(name), unresolved_marker(str(name), mark)))
                reasons.append(f"{mark}:{name}")
        assign(node_id, dependency_fingerprint(node.source_digest, children), reasons)

    return FingerprintGraphResult(
        values=values,
        edge_visits=edge_visits,
        node_computations=sum(computations.values()),
        unresolved_evaluations=unresolved_evaluations,
        computations_per_node=computations)


@dataclass(frozen=True)
class ArtifactReuse:
    reuse: bool
    provenance: str
    reasons: tuple

    def __post_init__(self):
        if self.provenance not in _ARTIFACT_PROVENANCE:
            raise ValueError(f"unknown provenance {self.provenance!r}")
        if self.provenance == "refused" and self.reuse:
            raise ValueError("a refused artifact is not reused")
        if self.provenance == "verified" and self.reasons:
            raise ValueError("verified provenance cannot carry incomplete reasons")
        if self.provenance != "verified" and not self.reasons:
            raise ValueError(f"{self.provenance} provenance requires reasons")


def decide_artifact_reuse(*, compiler_version, source_digest,
                          artifact_compiler, artifact_source_digest,
                          package, closure_status, dependency_builds):
    """Decide whether an existing artifact may be read.

    A matching compiler and immediate source digest are required and are
    not sufficient. Verified provenance also needs a non-empty package,
    ``closure_status == complete``, and one build row per dependency
    whose package, closure, compile status, and fingerprint are present.
    Anything short of that is exploratory when the compiler and source
    match, and refused when they do not. This does not delete a database.
    """
    refused = []
    if artifact_compiler != compiler_version or not compiler_version:
        refused.append("compiler-mismatch")
    if artifact_source_digest != source_digest or not source_digest:
        refused.append("source-digest-mismatch")
    if refused:
        return ArtifactReuse(False, "refused", tuple(refused))
    incomplete = []
    if not package:
        incomplete.append("package-absent")
    if closure_status != "complete":
        incomplete.append("closure-incomplete")
    if not dependency_builds:
        incomplete.append("dependency-builds-absent")
    else:
        for index, dep in enumerate(dependency_builds):
            if not isinstance(dep, dict):
                incomplete.append(f"dependency-unreadable:{index}")
                continue
            label = dep.get("module") or str(index)
            if dep.get("compile_status") != "ok":
                incomplete.append(f"dependency-compile:{label}")
            if dep.get("closure_status") != "complete":
                incomplete.append(f"dependency-closure:{label}")
            if not dep.get("package"):
                incomplete.append(f"dependency-package:{label}")
            if not dep.get("import_closure_digest"):
                incomplete.append(f"dependency-fingerprint:{label}")
    if incomplete:
        return ArtifactReuse(True, "exploratory", tuple(incomplete))
    return ArtifactReuse(True, "verified", ())

def module_root_pair(scan_root: str, module_root: str = "") -> tuple:
    """Real paths ``(scan_root, module_root)``. The module root contains
    the scan root. An empty module root means the scan root itself."""
    scan_real = os.path.realpath(scan_root)
    mod_real = os.path.realpath(module_root) if module_root else scan_real
    try:
        common = os.path.normcase(os.path.commonpath([
            os.path.normcase(scan_real), os.path.normcase(mod_real)]))
    except ValueError as exc:
        raise ValueError(
            "module_root must contain the scan root; "
            f"{scan_real} is not under {mod_real}") from exc
    if common != os.path.normcase(mod_real):
        raise ValueError(
            "module_root must contain the scan root; "
            f"{scan_real} is not under {mod_real}")
    return scan_real, mod_real

def root_id_of(root: str) -> str:
    return hashlib.sha256(os.path.realpath(root).encode()).hexdigest()

_RECORD_FIELDS = {f.name for f in fields(SourceRecord)}

def _record_from_dict(data: dict, path: Optional[str] = None) -> SourceRecord:
    """Build a record from stored JSON, tolerating legacy records that
    predate newer fields and ignoring unknown fields."""
    kw = {k: v for k, v in data.items() if k in _RECORD_FIELDS}
    if path is not None:
        kw["path"] = path
    kw.setdefault("path", "")
    if not isinstance(kw.get("imports", []), list):
        kw["imports"] = []
    if not isinstance(kw.get("import_modifiers", {}), dict):
        kw["import_modifiers"] = {}
    if not isinstance(kw.get("non_lean_imports", []), list):
        kw["non_lean_imports"] = []
    if not isinstance(kw.get("import_parse_anomalies", 0), int):
        kw["import_parse_anomalies"] = 0
    if not isinstance(kw.get("closure_incomplete_reasons", []), list):
        kw["closure_incomplete_reasons"] = []
    kw["verified_provenance"] = bool(kw.get("verified_provenance", False))
    if not isinstance(kw.get("size", 0), int):
        kw["size"] = 0
    kw["stale"] = bool(kw.get(
        "stale", kw.get("classification") not in _TERMINAL))
    return SourceRecord(**kw)

class Inventory:
    def __init__(self, db_path: str):
        self.db_path = os.path.abspath(db_path)
        self.conn = sqlite3.connect(db_path)
        self._mod_real = ""
        self._hit_cache = {}
        self._fp = None
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("""CREATE TABLE IF NOT EXISTS inventory_state(
            path TEXT PRIMARY KEY, sha256 TEXT, classification TEXT,
            record_json TEXT, updated REAL,
            stale INTEGER NOT NULL DEFAULT 0)""")
        cols = {r[1] for r in
                self.conn.execute("PRAGMA table_info(inventory_state)")}
        if "stale" not in cols:  # pre-IR003 DB: add queryable stale flag
            self.conn.execute(
                "ALTER TABLE inventory_state "
                "ADD COLUMN stale INTEGER NOT NULL DEFAULT 0")
        self.conn.commit()

    def close(self):
        self.conn.close()

    def _known(self, path: str):
        """(record dict | None if unknown | {} if corrupt/legacy-broken,
        classification column | None, needs_backfill). Legacy dicts are
        normalized with stale/stale_reason/root_id defaults."""
        path = inventory_path(path)
        row = self.conn.execute(
            "SELECT classification, record_json FROM inventory_state "
            "WHERE path=?", (path,)).fetchone()
        if not row:
            return None, None, False
        try:
            data = json.loads(row[1])
        except (ValueError, TypeError):
            return {}, row[0], False  # corrupt: matches nothing
        if not isinstance(data, dict):
            return {}, row[0], False
        backfill = any(k not in data
                       for k in ("stale", "stale_reason", "root_id"))
        data.setdefault("stale",
                        data.get("classification") not in _TERMINAL)
        data.setdefault("stale_reason", "")
        data.setdefault("root_id", "")
        return data, row[0], backfill or not data["root_id"]

    def _store(self, rec: SourceRecord):
        self.conn.execute(
            "INSERT INTO inventory_state"
            "(path,sha256,classification,record_json,updated,stale) "
            "VALUES(?,?,?,?,?,?) "
            "ON CONFLICT(path) DO UPDATE SET sha256=excluded.sha256,"
            "classification=excluded.classification,"
            "record_json=excluded.record_json,updated=excluded.updated,"
            "stale=excluded.stale",
            (rec.path, rec.sha256, rec.classification,
             json.dumps(asdict(rec)), time.time(), int(rec.stale)))

    def mark(self, path: str, compile_status=None, extraction_status=None):
        path = inventory_path(path)
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?", (path,)).fetchone()
        if not row:
            raise KeyError(path)
        rec = _record_from_dict(json.loads(row[0]), path)
        if "ok" in (compile_status, extraction_status) and (
                rec.stale or rec.classification != "ok"):
            raise ValueError(
                f"refusing to mark {path} ok: classification="
                f"{rec.classification} stale={rec.stale} "
                f"({rec.stale_reason or 'not current'}); reprocess first")
        if compile_status: rec.compile_status = compile_status
        if extraction_status: rec.extraction_status = extraction_status
        self._store(rec)
        self.conn.commit()

    def get(self, path: str) -> Optional[SourceRecord]:
        path = inventory_path(path)
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?", (path,)).fetchone()
        return _record_from_dict(json.loads(row[0]), path) if row else None

    def counts(self) -> dict:
        return dict(self.conn.execute(
            "SELECT classification, COUNT(*) FROM inventory_state GROUP BY 1"))

    def _identity_paths(self, key: str) -> list:
        cached = self._hit_cache.get(key)
        if cached is not None:
            return cached
        hits = [row[0] for row in self.conn.execute(
            "SELECT path FROM discovery WHERE module_canon=? ORDER BY path",
            (key,))]
        self._hit_cache[key] = hits
        return hits

    def _import_status(self, raw: str) -> str:
        """Classify one import against discovery.

        ``resolved`` is exactly one ``.lean`` path with that identity.
        ``ambiguous`` is more than one path. ``unsupported`` is a unique
        non-``.lean`` path. Otherwise the name denotes one path under the
        module root: a present file outside this scan is ``external``, a
        hole in an owned first-component directory is ``missing``, and
        every other miss is ``external``. No path suffix is consulted.
        """
        key = canon_module(raw)
        hits = self._identity_paths(key)
        if len(hits) > 1:
            return "ambiguous"
        if len(hits) == 1:
            if hits[0].lower().endswith(".lean"):
                return "resolved"
            return "unsupported"
        comps = module_components(key)
        if not comps or not self._mod_real:
            return "unsupported" if not comps else "external"
        denoted = os.path.join(self._mod_real, *comps) + ".lean"
        if os.path.isfile(denoted):
            return "external"
        owned = os.path.isdir(os.path.join(self._mod_real, comps[0]))
        return "missing" if owned else "external"

    def resolution_counts(self) -> dict:
        """Import edges against the latest discovery snapshot.

        ``package`` is not consulted. A unique path suffix is not a hit.
        Requires ``scan`` to have completed discovery on this connection.
        """
        buckets = {
            "resolved": 0, "ambiguous": 0, "external": 0,
            "missing": 0, "unsupported": 0,
        }
        unresolved_names = set()
        non_lean = 0
        for imports_json, side_json in self.conn.execute(
                "SELECT imports_json, side_imports_json FROM discovery"):
            for _raw in json.loads(side_json):
                non_lean += 1
            for raw in json.loads(imports_json):
                status = self._import_status(raw)
                buckets[status] += 1
                if status != "resolved":
                    unresolved_names.add(canon_module(raw))
        duplicates = self.conn.execute(
            "SELECT COUNT(*) FROM ("
            "SELECT module_canon FROM discovery GROUP BY module_canon "
            "HAVING COUNT(*) > 1)").fetchone()[0]
        certificates = 0
        for (blob,) in self.conn.execute(
                "SELECT record_json FROM inventory_state"):
            try:
                rec = json.loads(blob)
            except (ValueError, TypeError):
                continue
            if not isinstance(rec, dict):
                continue
            certified = bool(rec.get("closure_certificate"))
            complete = rec.get("closure_status") == "complete"
            if certified and not complete:
                raise ValueError(
                    "incomplete closure cannot receive a "
                    "complete-closure certificate")
            if complete and certified:
                certificates += 1
        unresolved = (buckets["ambiguous"] + buckets["external"]
                      + buckets["missing"] + buckets["unsupported"])
        return {
            "resolved_import_edges": buckets["resolved"],
            "ambiguous_import_edges": buckets["ambiguous"],
            "external_import_edges": buckets["external"],
            "missing_import_edges": buckets["missing"],
            "unsupported_import_edges": buckets["unsupported"],
            "non_lean_import_edges": non_lean,
            "unresolved_import_edges": unresolved,
            "unresolved_module_names": len(unresolved_names),
            "duplicate_module_identities": duplicates,
            "complete_closure_certificates": certificates,
        }

    @staticmethod
    def _import_columns(data: bytes, is_lean: bool) -> tuple:
        """Graph JSON, side JSON, modifier JSON, and the anomaly count.

        Import lines in a non-Lean file are a side record. They stay out
        of the Lean graph and out of ``dep-fp/v1``. A Lean file keeps
        every parsed target in the graph. Modifiers are stored beside
        that graph and are not a fingerprint input.
        """
        targets, modifiers, anomalies = parse_import_facts(
            data.decode("utf-8", "replace"), lean_header_only=is_lean)
        if is_lean:
            graph, side = targets, []
        else:
            graph, side = [], targets
        return (
            json.dumps(graph),
            json.dumps(side),
            json.dumps(modifiers, sort_keys=True),
            anomalies,
        )

    def _discover(self, root: str, module_root: str = "") -> int:
        """Pass 1: record every source's digest/module/imports in a temp
        table. Makes no classification or resume decisions, so later
        passes see the complete dependency graph and the complete path
        set regardless of walk order or batch. Raises on any walk/read
        error: an incomplete snapshot must never reconcile deletions.

        ``module`` is the path from ``module_root`` (default: the scan
        root), not a prefix taken from ``package``. ``imports_json`` is
        the Lean graph only.
        """
        self.conn.execute("DROP TABLE IF EXISTS temp.discovery")
        self.conn.execute("""CREATE TEMP TABLE discovery(
            path TEXT PRIMARY KEY, sha256 TEXT, git_blob TEXT, module TEXT,
            module_canon TEXT, imports_json TEXT, size INTEGER,
            side_imports_json TEXT, modifiers_json TEXT,
            anomaly_count INTEGER)""")
        seen = 0
        scan_real, mod_real = module_root_pair(root, module_root)
        self._mod_real = mod_real
        self._hit_cache = {}
        self._fp = None
        db_real = os.path.realpath(self.db_path)
        own_state = {db_real, db_real + "-wal", db_real + "-shm"}
        try:
            for rel_os in self._walk(root):
                if os.path.join(scan_real, rel_os) in own_state:
                    continue  # never inventory our own state DB
                rel = inventory_path(rel_os)
                with open(os.path.join(root, rel_os), "rb") as fh:
                    data = fh.read()
                mod_rel = os.path.relpath(
                    os.path.join(scan_real, rel_os), mod_real)
                module = module_of(mod_rel)
                graph, side, modifiers, anomalies = self._import_columns(
                    data, rel.lower().endswith(".lean"))
                self.conn.execute(
                    "INSERT INTO discovery(path, sha256, git_blob, module, "
                    "module_canon, imports_json, size, side_imports_json, "
                    "modifiers_json, anomaly_count) "
                    "VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (rel, hashlib.sha256(data).hexdigest(),
                     git_blob_digest(data), module, canon_module(module),
                     graph, len(data), side, modifiers, anomalies))
                seen += 1
            self.conn.execute(
                "CREATE INDEX discovery_module ON discovery(module_canon)")
            self._hit_cache = {}
            self._refresh_fingerprints()
            self.conn.commit()
        except Exception:
            # A partial walk is not a snapshot. Roll it back so pass 2
            # cannot mark files this walk never reached as deleted.
            self.conn.rollback()
            self._fp = None
            self._hit_cache = {}
            raise
        return seen

    def _refresh_fingerprints(self) -> FingerprintGraphResult:
        """One memoized fingerprint pass over the discovery snapshot.

        ``imports_json`` is the Lean graph. Side imports and modifiers
        are not inputs to ``dep-fp/v1``.
        """
        rows = self.conn.execute(
            "SELECT path, sha256, imports_json, anomaly_count "
            "FROM discovery")
        nodes = {}
        for path, sha, imports_json, anomalies in rows:
            edges = []
            for raw in json.loads(imports_json):
                status = self._import_status(raw)
                target = None
                if status == "resolved":
                    hits = self._identity_paths(canon_module(raw))
                    lean_hits = [hit for hit in hits
                                 if str(hit).lower().endswith(".lean")]
                    if len(lean_hits) == 1:
                        target = lean_hits[0]
                    else:
                        status = "ambiguous"
                edges.append((canon_module(raw), status, target))
            nodes[path] = FingerprintNode(
                source_digest=sha, edges=tuple(edges),
                certifiable=str(path).lower().endswith(".lean"),
                incomplete_reasons=(("import-parse-anomaly",)
                                    if anomalies else ()))
        self._fp = fingerprint_dependencies(nodes)
        return self._fp

    def _stored_closure(self, rel: str, imports: list) -> tuple:
        """``(fingerprint, certificate, status, reasons)`` for ``rel``.

        ``imports`` is the discovery list already folded into the graph.
        The certificate is empty unless ``status`` is ``complete``.
        """
        del imports
        if self._fp is None or rel not in self._fp.values:
            self._refresh_fingerprints()
        value = self._fp.values[rel]
        if value.status == "complete" and value.certificate != value.fingerprint:
            raise ValueError(
                "complete-closure certificate must equal its fingerprint")
        if value.status != "complete" and value.certificate:
            raise ValueError(
                "incomplete closure cannot receive a "
                "complete-closure certificate")
        return (value.fingerprint, value.certificate, value.status,
                list(value.reasons))

    @staticmethod
    def _mismatch_reasons(known: Optional[dict], *, sha256, repo_revision,
                          package, pinned_toolchain, checked_toolchain,
                          imports, closure_digest, module=None,
                          root_id="", closure_status=None,
                          closure_certificate=None,
                          closure_digest_version=None,
                          closure_incomplete_reasons=None,
                          import_modifiers=None,
                          non_lean_imports=None,
                          import_parse_anomalies=None,
                          import_parser_version=None) -> list:
        """Resume-key components that differ from the current scan.
        Empty means the stored record may be skipped as current.
        A ``None`` current value is not compared, so an old caller does
        not invalidate every row. The scan passes the three import facts.
        """
        if not known:
            return ["corrupt_record"] if known is not None else ["unprocessed"]
        reasons = []
        for name, current in (
                ("sha256", sha256), ("repo_revision", repo_revision),
                ("package", package),
                ("pinned_toolchain", pinned_toolchain),
                ("checked_toolchain", checked_toolchain),
                ("imports", imports),
                ("import_modifiers", import_modifiers),
                ("non_lean_imports", non_lean_imports),
                ("import_parse_anomalies", import_parse_anomalies),
                ("import_parser_version", import_parser_version),
                ("import_closure_digest", closure_digest),
                ("closure_status", closure_status),
                ("closure_certificate", closure_certificate),
                ("closure_digest_version", closure_digest_version),
                ("closure_incomplete_reasons", closure_incomplete_reasons),
                ("module", module)):
            if name in ("imports", "closure_incomplete_reasons",
                        "non_lean_imports"):
                default = []
            elif name == "import_modifiers":
                default = {}
            elif name == "import_parse_anomalies":
                default = 0
            else:
                default = ""
            if current is not None and known.get(name, default) != current:
                reasons.append(name)
        if root_id and known.get("root_id", "") not in ("", root_id):
            reasons.append("root_id")
        if known.get("classification") not in _TERMINAL:
            reasons.append("classification:" + str(known.get("classification")))
        if known.get("stale", known.get("classification") not in _TERMINAL):
            reasons.append("stale")
        return reasons

    @staticmethod
    def _was_current(known: Optional[dict], classification_col) -> bool:
        """Was this record exposed as current evidence before this scan?
        A terminal classification counts even if a stale flag was also
        set inconsistently; corrupt JSON counts by its column."""
        if known is None:
            return False
        if not known:
            return classification_col in _TERMINAL
        return known.get("classification") in _TERMINAL

    def scan(self, root: str, *, repo_revision="", package="",
             pinned_toolchain="", checked_toolchain="",
             module_root: str = "",
             batch: Optional[int] = None, expected: Optional[list] = None) -> dict:
        """One pass: complete discovery, unbounded immediate invalidation
        and deletion reconciliation, then at most ``batch`` records
        reprocessed (``batch=None``: all; ``batch=0``: none, but stale
        marking and deletion reconciliation still happen). Idempotent:
        records whose full resume key is unchanged are skipped. Returns
        per-scan stats: seen/processed/skipped/invalidated (records that
        stopped being current this scan)/missing (absent known or
        expected paths observed)/deleted (newly missing)/unsupported
        (processed this scan)/stale_pending == remaining_estimate
        (discovered records still awaiting reprocessing)/
        discovery_complete/root_id. Call again to resume after a batch
        limit; scans converge. Raises if discovery cannot complete."""
        if batch is not None and (isinstance(batch, bool)
                                  or not isinstance(batch, int)
                                  or batch < 0):
            raise ValueError("batch must be an int >= 0 or None")
        if not os.path.exists(root):
            raise FileNotFoundError(root)
        if not os.path.isdir(root):
            raise NotADirectoryError(root)
        scan_real, mod_real = module_root_pair(root, module_root)

        def module_at(rel: str) -> str:
            return module_of(os.path.relpath(
                os.path.join(scan_real, rel), mod_real))

        rid = root_id_of(root)
        stats = dict(seen=0, processed=0, skipped=0, invalidated=0,
                     missing=0, deleted=0, unsupported=0,
                     stale_pending=0, remaining_estimate=None,
                     discovery_complete=True, root_id=rid,
                     dependency_fingerprint_version=
                     DEPENDENCY_FINGERPRINT_VERSION,
                     import_parser_version=IMPORT_PARSER_VERSION,
                     import_extraction="syntactic-header-parse; "
                     "not elaborator-verified")
        toolchain_mismatch = bool(pinned_toolchain and checked_toolchain
                                  and pinned_toolchain != checked_toolchain)
        stats["seen"] = self._discover(root, module_root)
        if self._fp is None:
            stats["dependency_edge_visits"] = None
            stats["dependency_node_computations"] = None
        else:
            stats["dependency_edge_visits"] = self._fp.edge_visits
            stats["dependency_node_computations"] = self._fp.node_computations

        def snapshot(rel, sha, blob, module, imports, closure, size,
                     classification, stale, reason, certificate, cstatus,
                     creasons, modifiers=None, side=None, anomalies=0):
            if cstatus != "complete" and certificate:
                raise ValueError(
                    "incomplete closure cannot receive a "
                    "complete-closure certificate")
            if cstatus == "complete" and certificate != closure:
                raise ValueError(
                    "complete-closure certificate must equal its fingerprint")
            return SourceRecord(
                path=rel, repo_revision=repo_revision, git_blob=blob,
                sha256=sha, package=package, module=module,
                pinned_toolchain=pinned_toolchain,
                checked_toolchain=checked_toolchain, imports=imports,
                import_modifiers=dict(modifiers or {}),
                non_lean_imports=list(side or []),
                import_parse_anomalies=int(anomalies or 0),
                import_parser_version=IMPORT_PARSER_VERSION,
                import_closure_digest=closure,
                closure_certificate=certificate, closure_status=cstatus,
                closure_digest_version=DEPENDENCY_FINGERPRINT_VERSION,
                closure_incomplete_reasons=list(creasons),
                classification=classification,
                size=size, root_id=rid, stale=stale, stale_reason=reason)

        # Pass 2a: immediate invalidation sweep over the complete
        # snapshot. Every mismatched/new record is stored stale now;
        # batch does not apply here.
        self.conn.execute("DROP TABLE IF EXISTS temp.pending")
        self.conn.execute("""CREATE TEMP TABLE pending(
            path TEXT PRIMARY KEY, closure_digest TEXT)""")
        writes = 0
        rows = self.conn.execute(
            "SELECT path, sha256, git_blob, module, imports_json, size, "
            "side_imports_json, modifiers_json, anomaly_count "
            "FROM discovery ORDER BY path")
        for (rel, sha, blob, module, imports_json, size, side_json,
             modifiers_json, anomalies) in rows:
            imports = json.loads(imports_json)
            side = json.loads(side_json)
            modifiers = json.loads(modifiers_json)
            closure, certificate, cstatus, creasons = self._stored_closure(
                rel, imports)
            known, col_class, backfill = self._known(rel)
            if known is None:
                self._store(snapshot(rel, sha, blob, module, imports,
                                     closure, size, "unscanned", True,
                                     "unprocessed", "", "incomplete", [],
                                     modifiers, side, anomalies))
                self.conn.execute("INSERT INTO pending VALUES(?,?)",
                                  (rel, closure))
                writes += 1
            else:
                reasons = self._mismatch_reasons(
                    known, sha256=sha, repo_revision=repo_revision,
                    package=package, pinned_toolchain=pinned_toolchain,
                    checked_toolchain=checked_toolchain, imports=imports,
                    closure_digest=closure, module=module, root_id=rid,
                    closure_status=cstatus,
                    closure_certificate=certificate,
                    closure_digest_version=DEPENDENCY_FINGERPRINT_VERSION,
                    closure_incomplete_reasons=creasons,
                    import_modifiers=modifiers,
                    non_lean_imports=side,
                    import_parse_anomalies=anomalies,
                    import_parser_version=IMPORT_PARSER_VERSION)
                if not reasons:
                    stats["skipped"] += 1
                    if backfill:  # legacy record: fill root_id/stale fields
                        rec = _record_from_dict(known, rel)
                        rec.root_id = rid
                        self._store(rec)
                        writes += 1
                    continue
                if self._was_current(known, col_class):
                    stats["invalidated"] += 1
                self.conn.execute("INSERT INTO pending VALUES(?,?)",
                                  (rel, closure))
                if not known:  # corrupt record: no identity to retain
                    self._store(snapshot(rel, sha, blob, module, imports,
                                         closure, size, "unscanned", True,
                                         "corrupt_record", "", "incomplete",
                                         [], modifiers, side, anomalies))
                else:
                    # Demote, retaining last-known identity/environment
                    # for derived-evidence invalidation downstream.
                    rec = _record_from_dict(known, rel)
                    substantive = [r for r in reasons
                                   if r != "stale"
                                   and not r.startswith("classification:")]
                    if substantive:
                        rec.stale_reason = ("resume_key_mismatch:"
                                            + ",".join(substantive))
                    elif known.get("classification") == "missing":
                        rec.stale_reason = "stale_pending:reappeared"
                    elif not rec.stale_reason:
                        rec.stale_reason = "stale_pending"
                    rec.classification = "unscanned"
                    rec.stale = True
                    rec.compile_status = "not_attempted"
                    rec.extraction_status = "not_attempted"
                    rec.verified_provenance = False
                    if rec.extraction_provenance == "verified":
                        rec.extraction_provenance = ""
                    rec.closure_certificate = ""
                    rec.closure_status = "incomplete"
                    if not rec.root_id:
                        rec.root_id = rid
                    self._store(rec)
                writes += 1
            if writes % 500 == 0:
                self.conn.commit()

        # Pass 2b: deletion reconciliation against the complete
        # snapshot, same root scope only. Absent previously known paths
        # become missing/stale; no explicit `expected` needed.
        self.conn.execute("DROP TABLE IF EXISTS temp.absent")
        self.conn.execute("CREATE TEMP TABLE absent(path TEXT PRIMARY KEY)")
        self.conn.execute(
            "INSERT INTO absent SELECT path FROM inventory_state "
            "WHERE path NOT IN (SELECT path FROM discovery)")
        for (rel,) in self.conn.execute(
                "SELECT path FROM absent ORDER BY path"):
            known, col_class, _ = self._known(rel)
            if known and known.get("root_id", "") not in ("", rid):
                continue  # another root's record: out of scope
            stats["missing"] += 1
            was_missing = (col_class == "missing" if not known
                           else known.get("classification") == "missing")
            if not was_missing:
                stats["deleted"] += 1
                if self._was_current(known, col_class):
                    stats["invalidated"] += 1
            if not known:  # corrupt record for a vanished path
                rec = SourceRecord(path=rel, module=module_at(rel),
                                   root_id=rid, classification="missing",
                                   stale=True, stale_reason="deleted")
            else:
                rec = _record_from_dict(known, rel)
                rec.classification = "missing"
                rec.stale = True
                rec.compile_status = "not_attempted"
                rec.extraction_status = "not_attempted"
                if not was_missing or not rec.stale_reason:
                    rec.stale_reason = "deleted"
                if not rec.root_id:
                    rec.root_id = rid
            self._store(rec)
            writes += 1
            if writes % 500 == 0:
                self.conn.commit()

        # Expected-but-absent paths not already reconciled above.
        for rel in dict.fromkeys(inventory_path(p)
                                 for p in (expected or [])):
            if self.conn.execute(
                    "SELECT 1 FROM discovery WHERE path=?", (rel,)).fetchone() \
                    or os.path.exists(os.path.join(root, rel)):
                continue
            known, col_class, _ = self._known(rel)
            if known and known.get("root_id", "") in ("", rid):
                continue  # absent known path: counted in pass 2b
            stats["missing"] += 1
            if known is not None and col_class != "missing":
                # Explicitly expected in this root but held under
                # another root's scope: it is missing here.
                stats["deleted"] += 1
                if self._was_current(known, col_class):
                    stats["invalidated"] += 1
            self._store(SourceRecord(
                path=rel, repo_revision=repo_revision, package=package,
                module=module_at(rel), pinned_toolchain=pinned_toolchain,
                checked_toolchain=checked_toolchain,
                classification="missing", root_id=rid, stale=True,
                stale_reason="expected_missing"))
        # Invalidation/reconciliation durable before bounded reprocessing.
        self.conn.commit()

        # Pass 3: bounded reprocessing of pending records only.
        pending_total = self.conn.execute(
            "SELECT COUNT(*) FROM pending").fetchone()[0]
        limit = "" if batch is None else f" LIMIT {int(batch)}"
        rows = self.conn.execute(
            "SELECT d.path, d.sha256, d.git_blob, d.module, "
            "d.imports_json, d.size, d.side_imports_json, "
            "d.modifiers_json, d.anomaly_count, p.closure_digest "
            "FROM pending p JOIN discovery d ON d.path = p.path "
            "ORDER BY d.path" + limit)
        for (rel, sha, blob, module, imports_json, size, side_json,
             modifiers_json, anomalies, _pending) in rows:
            imports = json.loads(imports_json)
            closure, certificate, cstatus, creasons = self._stored_closure(
                rel, imports)
            rec = snapshot(rel, sha, blob, module, imports,
                           closure, size, "ok", False, "",
                           certificate, cstatus, creasons,
                           json.loads(modifiers_json), json.loads(side_json),
                           anomalies)
            if not rel.endswith(".lean") or toolchain_mismatch:
                rec.classification = "unsupported"
                stats["unsupported"] += 1
            self._store(rec)
            stats["processed"] += 1
            if stats["processed"] % 500 == 0:
                self.conn.commit()
        stats["stale_pending"] = pending_total - stats["processed"]
        stats["remaining_estimate"] = stats["stale_pending"]
        self.conn.commit()
        return stats

    @staticmethod
    def _walk(root: str) -> Iterator[str]:
        def _raise(err):
            raise err
        for dirpath, dirnames, filenames in os.walk(root, onerror=_raise):
            dirnames.sort()
            for fn in sorted(filenames):
                yield os.path.relpath(os.path.join(dirpath, fn), root)

    def note_artifact_reuse(self, path, **kwargs):
        """Record reuse for one source. Does not touch other rows.

        Verified provenance is never copied from a sibling. A stale or
        non-ok record cannot receive it. Refusing reuse does not delete
        the inventory database.
        """
        path = inventory_path(path)
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?",
            (path,)).fetchone()
        if not row:
            raise KeyError(path)
        rec = _record_from_dict(json.loads(row[0]), path)
        decision = decide_artifact_reuse(**kwargs)
        if decision.provenance == "verified" and (
                rec.stale or rec.classification != "ok"):
            decision = ArtifactReuse(
                True, "exploratory",
                tuple(decision.reasons) + ("record-not-current",))
        rec.extraction_provenance = decision.provenance
        rec.verified_provenance = decision.provenance == "verified"
        if decision.provenance == "refused":
            rec.extraction_status = "not_attempted"
        elif decision.provenance == "exploratory":
            rec.extraction_status = "ok"
            rec.coverage_stage = "elaborated"
        else:
            rec.extraction_status = "ok"
            rec.coverage_stage = "typed-extracted"
        self._store(rec)
        self.conn.commit()
        return decision


class LeanInventory(Inventory):
    """Dedicated source-only inventory. Keep separate databases per root."""

    @staticmethod
    def _walk(root):
        for path in Inventory._walk(root):
            if path.endswith(".lean"):
                yield path


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="aleph_ir.inventory")
    ap.add_argument("root"); ap.add_argument("--db", required=True)
    ap.add_argument("--batch", type=int, default=None)
    ap.add_argument("--revision", default=""); ap.add_argument("--package", default="")
    ap.add_argument("--module-root", default="",
                    help="Lean module root containing the scan root. "
                         "Default: the scan root. package is not a prefix.")
    ap.add_argument("--pinned-toolchain", default="")
    ap.add_argument("--checked-toolchain", default="")
    ap.add_argument("--lean-only", action="store_true", help="Use a dedicated DB per Lean source root")
    a = ap.parse_args(argv)
    inv = (LeanInventory if a.lean_only else Inventory)(a.db)
    stats = inv.scan(a.root, repo_revision=a.revision, package=a.package,
                     pinned_toolchain=a.pinned_toolchain,
                     checked_toolchain=a.checked_toolchain,
                     module_root=a.module_root, batch=a.batch)
    print(json.dumps({"stats": stats, "counts": inv.counts(),
                      "resolution": inv.resolution_counts()}, sort_keys=True))
    inv.close()
    return 0

if __name__ == "__main__":
    sys.exit(main())
