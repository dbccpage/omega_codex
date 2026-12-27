"""Pure Lean module identity, import-header grammar, dep-fp/v1 fingerprinting,
and artifact-reuse domain rules (extracted from `inventory.py`).

AuthorityEffect: None. Zero sqlite3, os, subprocess, or argparse imports.
"""
from __future__ import annotations
import hashlib, posixpath, re
from dataclasses import dataclass, field
from typing import Optional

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
    return posixpath.normpath(relpath.replace("\\", "/"))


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

