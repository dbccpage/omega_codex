"""Shared versioned record schemas (MUSE-IR-002 remediation slice D).

AuthorityEffect: None.  This module is the *one* adaptation point between
the producers and consumers of declaration / evidence records:

  * ``lean/ExportIR.lean`` emits declaration JSONL with ``source_file``,
    ``level_params`` (names), ``type_tree`` / ``body_tree`` and
    ``schema_version: 1``;
  * the pilot ``Export.lean`` emitted 6-field list rows
    ``[file, name, kind, universe_count, type_tree, body]``;
  * ``aleph_ir.verify`` emits a JSON *array* of checked-edge rows carrying
    ``class`` / ``relation`` (e.g. ``kernel-definitional``,
    ``proved-logical-iff``) and a full toolchain string plus label
    (``Lean (version 4.35.0, ...) [toolchain-upgraded]``);
  * pilot evidence is TSV with ``evidence`` / ``check`` in
    ``RFL`` / ``IFF`` / ``SEPARATED`` / ``UNRESOLVED`` and a bare version.

Before this module, ``evaluate.load_ir`` looked for ``file`` / ``universes``
(so ExportIR rows lost source identity, got universe count 0 and the wrong
corpus) and ``evaluate.load_edges`` expected JSONL/TSV with
``evidence``/``check`` and an exact ``"4.35.0"`` toolchain (so verifier
output crashed the loader or degraded to UNRESOLVED / toolchain-mismatch).
Consumers now normalize through here; both old and new field names are
accepted, so a producer mid-change cannot silently break a consumer.

Canonical declaration record (``DECLARATION_SCHEMA_VERSION = 1``, matching
ExportIR's emitted ``schema_version`` and ``ir.DeclRecord``)::

    {schema_version, module, source_file, name, kind, level_params,
     universe_count, type_tree, body_tree, corpus, ...producer extras...}

Canonical evidence record (``EVIDENCE_SCHEMA_VERSION = 2``,
MUSE-IR-003 slice C)::

    {schema_version, left, right, evidence, class, relation,
     toolchain, toolchain_raw, owner,
     proposition, contract, scope, hypotheses, substitution,
     proof_artifact, environment, env_manifest, environment_kind,
     env_partial_fingerprint, evidence_complete, incomplete_reasons,
     ...producer extras...}

``evidence`` is the coarse evaluator class (RFL/IFF/SEPARATED/UNRESOLVED);
``class``/``relation`` preserve the verifier's finer class verbatim, so
normalization loses no information.  ``toolchain`` is the normalized bare
version (``"4.35.0"``); ``toolchain_raw`` preserves the recorded string.
A toolchain that carries no recognizable version normalizes to ``None``
(unknown), never to a guessed version.

Evidence v1 -> v2: v1 rows carried no proposition, so two proofs sharing
a theorem name (e.g. ``check0`` for ``P 0 ↔ Q 0`` and ``P 1 ↔ Q 1``) were
indistinguishable.  V2 carries the elaborated ``proposition`` (aliases
``statement``), ``contract``, ``scope``, ``hypotheses``, ``substitution``
and ``proof_artifact`` (aliases ``proof`` / ``proof_term``) plus the
environment identity and its kind.  V1 rows are still accepted and
normalized to v2, but missing fields stay missing: such a row is
``evidence_complete=False`` (unpromotable as current evidence), never
silently upgraded.  ``environment_kind`` distinguishes a
``partial-replay-fingerprint`` (the verifier's ``env_digest``; capped
below environment-compatible, see ``evaluate.evidence_status``) from a
``full-environment-manifest`` identity.
"""
from __future__ import annotations

import json
import re

DECLARATION_SCHEMA_VERSION = 1
EVIDENCE_SCHEMA_VERSION = 2

# Environment-identity kinds.  A partial fingerprint hashes only part of
# the checking environment (see verify.compute_env_digest gaps), so an
# equal partial fingerprint never establishes environment compatibility.
PARTIAL_FINGERPRINT_KIND = "partial-replay-fingerprint"
FULL_ENVIRONMENT_KIND = "full-environment-manifest"
# Back-compat alias: the declaration schema is the one producers stamp.
SCHEMA_VERSION = DECLARATION_SCHEMA_VERSION

DECLARATION_FIELDS = (
    "schema_version", "module", "source_file", "name", "kind",
    "level_params", "universe_count", "type_tree", "body_tree", "corpus",
)
EVIDENCE_FIELDS = (
    "schema_version", "left", "right", "evidence", "class", "relation",
    "toolchain", "toolchain_raw", "owner",
    "proposition", "contract", "scope", "hypotheses", "substitution",
    "proof_artifact", "environment", "env_manifest", "environment_kind",
    "env_partial_fingerprint", "evidence_complete", "incomplete_reasons",
)

# Verifier fine class -> coarse evaluator evidence class.  Only classes
# that replayed a proof of definitional / logical equivalence are
# positive; conditional and proved-propositional are NOT promoted to a
# bridge (hypotheses undischarged / statement shape not an equivalence),
# and unresolved is never a separation.
CLASS_TO_EVIDENCE = {
    "exact-structural": "RFL",
    "kernel-definitional": "RFL",
    "proved-logical-iff": "IFF",
    "proved-propositional": "UNRESOLVED",
    "conditional": "UNRESOLVED",
    "verified-separating-counterexample": "SEPARATED",
    # Kernel-checked statement whose shape did not validate an edge
    # contract (slice B): statement evidence only, edge unresolved.
    "kernel-checked-statement": "UNRESOLVED",
    # IR003 scope classes: never coarse equivalence/separation evidence.
    "specialized-agreement": "UNRESOLVED",
    "vacuous-no-promotion": "UNRESOLVED",
    "unresolved": "UNRESOLVED",
    # already-coarse spellings pass through
    "rfl": "RFL",
    "iff": "IFF",
    "separated": "SEPARATED",
}
EVIDENCE_CLASSES = ("RFL", "IFF", "SEPARATED", "UNRESOLVED")
POSITIVE_EVIDENCE = frozenset({"RFL", "IFF"})

_VERSION_RE = re.compile(r"(\d+\.\d+\.\d+(?:[-+][0-9A-Za-z.-]+)?)")


def normalize_toolchain(raw) -> str | None:
    """Bare version from any recorded toolchain string, else ``None``.

    ``"4.35.0"`` -> ``"4.35.0"``; ``"Lean (version 4.35.0, x86_64-...,
    commit ..., Release) [toolchain-upgraded]"`` -> ``"4.35.0"``;
    ``"leanprover/lean4:v4.33.0"`` -> ``"4.33.0"``; ``None``/``""``/
    version-free strings -> ``None`` (unknown, not a guess).
    """
    if raw is None:
        return None
    m = _VERSION_RE.search(str(raw))
    return m.group(1) if m else None


def toolchain_matches(recorded, expected) -> bool:
    """True iff both normalize to the same known version."""
    r, e = normalize_toolchain(recorded), normalize_toolchain(expected)
    return r is not None and r == e


def evidence_of(row: dict) -> str:
    """Coarse evidence class from any producer's row (old or new names)."""
    for key in ("evidence", "check", "class", "relation"):
        val = row.get(key)
        if val is None or str(val).strip() == "":
            continue
        v = str(val).strip()
        if v.upper() in EVIDENCE_CLASSES:
            return v.upper()
        mapped = CLASS_TO_EVIDENCE.get(v) or CLASS_TO_EVIDENCE.get(v.lower())
        if mapped:
            return mapped
        # Unknown non-empty class: not evidence of anything; keep looking
        # at lower-priority fields, else UNRESOLVED below.
    return "UNRESOLVED"


def corpus_of(source_file: str = "", module: str = "", name: str = "",
              explicit=None) -> str:
    """Corpus classification from explicit field, else source identity.

    Explicit ``corpus``/``group`` wins.  Otherwise an ``Aleph`` component
    in the source path, module, or declaration namespace classifies as
    ``"Aleph"`` and a ``Math``/``Mathlib`` component as ``"Math"`` (the
    pilot two-corpus join); the pilot layout ``out/<non-Aleph>/...`` is
    the Math side.  Anything else is classified by its module head /
    source stem / namespace head -- never silently as ``"Math"``, which
    was the pre-remediation behaviour for ExportIR rows (whose
    ``source_file`` the evaluator never read).
    """
    if explicit:
        return str(explicit)
    src = str(source_file or "").replace("\\", "/")
    tokens: list[str] = []
    for text in (src, str(module or "")):
        tokens += [t for t in re.split(r"[/.]", text) if t]
    name_head = str(name or "").split(".", 1)[0]
    if "Aleph" in tokens or name_head == "Aleph":
        return "Aleph"
    if "Math" in tokens or "Mathlib" in tokens or name_head in ("Math", "Mathlib"):
        return "Math"
    if src.startswith("out/"):  # pilot layout: out/Aleph/... vs the rest
        return "Math"
    if module:
        return str(module).split(".", 1)[0]
    stem = src.rsplit("/", 1)[-1]
    for suffix in (".olean", ".lean"):
        if stem.endswith(suffix):
            stem = stem[: -len(suffix)]
    if stem:
        return stem.split(".", 1)[0]
    return name_head or "unknown"


def normalize_declaration_row(row) -> dict:
    """Any producer's declaration row -> canonical declaration record.

    Accepts ExportIR dicts (``source_file``/``level_params``/
    ``type_tree``/``body_tree``), ``ir.DeclRecord`` dicts, evaluator-style
    dicts (``file``/``universes``/``type``/``body``), and pilot 6-field
    list rows.  Producer extras are preserved.
    """
    if isinstance(row, (list, tuple)):  # pilot Export.lean row
        file, name, kind, universes, type_tree, body = row[:6]
        out = {
            "schema_version": 0,  # pilot rows predate versioning
            "module": "",
            "source_file": str(file),
            "name": str(name),
            "kind": str(kind),
            "level_params": [f"u_{i}" for i in range(int(universes))],
            "universe_count": int(universes),
            "type_tree": type_tree,
            "body_tree": body,
        }
        out["corpus"] = corpus_of(out["source_file"], "", out["name"])
        return out
    if not isinstance(row, dict):
        raise ValueError(f"declaration row is not an object/list: {row!r:.200}")
    out = dict(row)  # preserve producer extras (binders, deps, extra, ...)
    source_file = str(row.get("source_file") or row.get("file") or "")
    module = str(row.get("module") or "")
    level_params = row.get("level_params")
    if level_params is None:
        count = row.get("universe_count", row.get("universes", 0))
        level_params = [f"u_{i}" for i in range(int(count or 0))]
    level_params = [str(p) for p in level_params]
    out.update({
        "schema_version": int(row.get("schema_version")
                              or DECLARATION_SCHEMA_VERSION),
        "module": module,
        "source_file": source_file,
        "name": str(row["name"]),
        "kind": str(row.get("kind") or "def"),
        "level_params": level_params,
        "universe_count": len(level_params),
        "type_tree": row.get("type_tree", row.get("type")),
        "body_tree": row.get("body_tree", row.get("body")),
        "corpus": corpus_of(source_file, module, str(row["name"]),
                            explicit=row.get("corpus") or row.get("group")),
    })
    return out


def evidence_completeness(*, proposition=None, contract=None,
                          proof_artifact=None, environment=None,
                          env_manifest=None) -> tuple[bool, list]:
    """(complete, incomplete_reasons) for one piece of checked evidence.

    Complete evidence names what was proved (elaborated ``proposition``),
    under which ``contract``, by which ``proof_artifact``, in which
    environment (``env_manifest`` or an ``environment`` identity).  A
    missing proposition is the load-bearing case: without it the record
    cannot distinguish two proofs sharing a theorem name, so it is
    incomplete and unpromotable as current evidence, however it is
    labelled elsewhere.  ``hypotheses=[]`` / ``substitution={}`` are
    legitimately empty and do not affect completeness; unknown (``None``)
    hypotheses are recorded as such by callers, not guessed here.
    """
    reasons = []
    if proposition is None or proposition == "":
        reasons.append("proposition")
    if contract is None or contract == "":
        reasons.append("contract")
    if proof_artifact is None or proof_artifact == "":
        reasons.append("proof_artifact")
    if not environment and not env_manifest:
        reasons.append("environment")
    return (not reasons, reasons)


def _first_present(row: dict, *keys):
    for key in keys:
        if row.get(key) is not None:
            return row[key]
    return None


def normalize_evidence_row(row: dict, *, toolchain=None) -> dict:
    """Any producer's evidence row -> canonical evidence record (v2).

    Accepts verifier rows (``class``/``relation``, full toolchain string),
    pilot TSV rows (``Aleph``/``Math``/``evidence`` or ``check``), and
    generic ``left``/``right`` rows.  ``toolchain`` supplies a stamp for
    rows that carry none (e.g. pilot results.tsv recorded under 4.33.0);
    a row's own stamp always wins.  Proposition-bearing aliases
    (``statement``, ``contract_shape``, ``proof``/``proof_term``,
    ``env_digest``) are canonicalized; absent fields stay ``None`` and
    the row is marked incomplete rather than upgraded.
    """
    if not isinstance(row, dict):
        raise ValueError(f"evidence row is not an object: {row!r:.200}")
    out = dict(row)  # preserve producer extras (proof, axioms, attempts...)
    raw_toolchain = row.get("toolchain") or row.get("toolchain_raw") \
        or toolchain
    fine = row.get("class") or row.get("relation")
    proposition = _first_present(row, "proposition", "statement")
    contract = _first_present(row, "contract", "contract_shape",
                              "validated_edge_contract")
    proof_artifact = _first_present(row, "proof_artifact", "proof",
                                    "proof_term")
    env_manifest = _first_present(row, "env_manifest", "environment_manifest")
    environment = _first_present(row, "environment", "env_digest",
                                 "env_partial_fingerprint")
    environment_kind = _first_present(row, "environment_kind",
                                      "env_fingerprint_kind",
                                      "fingerprint_kind")
    if environment_kind is None and row.get("env_partial_fingerprint"):
        environment_kind = PARTIAL_FINGERPRINT_KIND
    complete, reasons = evidence_completeness(
        proposition=proposition, contract=contract,
        proof_artifact=proof_artifact, environment=environment,
        env_manifest=env_manifest)
    out.update({
        # Output is always the current canonical version; a v1 input is
        # normalized, with its missing proposition left missing (above).
        "schema_version": EVIDENCE_SCHEMA_VERSION,
        "left": str(row.get("left") or row.get("Aleph") or ""),
        "right": str(row.get("right") or row.get("Math") or ""),
        "evidence": evidence_of(row),
        "class": fine,
        "relation": row.get("relation") or fine,
        "toolchain": normalize_toolchain(raw_toolchain),
        "toolchain_raw": raw_toolchain,
        "owner": row.get("owner"),
        "proposition": proposition,
        "contract": contract,
        "scope": row.get("scope"),
        "hypotheses": row.get("hypotheses"),
        "substitution": row.get("substitution"),
        "proof_artifact": proof_artifact,
        "environment": environment,
        "env_manifest": env_manifest,
        "environment_kind": environment_kind,
        "env_partial_fingerprint": row.get("env_partial_fingerprint"),
        "evidence_complete": complete,
        "incomplete_reasons": reasons,
    })
    return out


def parse_rows_text(text: str, *, suffix: str = "") -> list:
    """Parse producer output text into raw rows, format-sniffed.

    Handles a JSON array (verifier output), JSONL (exporter output; each
    line an object or a pilot list row), and TSV with a header row (pilot
    evidence).  ``suffix`` (``.tsv``/``.json``/``.jsonl``) breaks ties but
    content wins: a ``.json`` file holding JSONL and vice versa both parse.
    """
    stripped = text.strip()
    if not stripped:
        return []
    if stripped.startswith("["):
        try:
            data = json.loads(stripped)
        except json.JSONDecodeError:
            data = None
        if isinstance(data, list):
            # A JSON array of rows (verifier) vs one pilot list row per
            # line (JSONL): array-of-arrays/objects spanning the whole
            # text is the former; a single pilot row is a 6-list whose
            # elements are scalars/trees, not row dicts.
            if all(isinstance(r, dict) for r in data):
                return data
            if suffix == ".json":
                return data
    lines = [l for l in text.splitlines() if l.strip()]
    if suffix == ".tsv" or (lines and "\t" in lines[0]
                            and not lines[0].lstrip().startswith(("{", "["))):
        header = lines[0].split("\t")
        return [dict(zip(header, l.split("\t"))) for l in lines[1:]]
    return [json.loads(l) for l in lines]


def load_declaration_rows(path) -> list[dict]:
    """Declaration records from a producer file, canonicalized."""
    from pathlib import Path
    text = Path(path).read_text()
    return [normalize_declaration_row(r)
            for r in parse_rows_text(text, suffix=Path(path).suffix)]


def load_evidence_rows(path, *, toolchain=None) -> list[dict]:
    """Evidence records from a producer file, canonicalized."""
    from pathlib import Path
    text = Path(path).read_text()
    return [normalize_evidence_row(r, toolchain=toolchain)
            for r in parse_rows_text(text, suffix=Path(path).suffix)]

DECLARATION_AUDIT_SCHEMA = "aleph-ir-declaration-audit/v1"
