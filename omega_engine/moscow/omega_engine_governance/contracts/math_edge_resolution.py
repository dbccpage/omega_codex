"""Math contract edge-resolution report (Phase 1, measurement only).

Contracts under `contracts_math/` express their dependency edges as prose entries
in a flat `relationships:` list, using a legacy URN dialect:

    relationships:
    - urn:math:contract:LinearMap:v0.1.0 serves as defines_original_and_adjoint_maps

Nothing in the corpus owns a `urn:math:contract:*` identifier, so essentially the
whole math dependency graph dangles. This module measures that graph without
mutating it: it resolves each legacy target against the real `urn:omega:math:*`
identifiers, classifies each prose label into a small controlled relation
vocabulary, and reports every target it could not resolve.

Reading or reporting a contract does not promote authority.
AuthorityEffect: None.
"""

from __future__ import annotations




import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Mapping

_PACKAGE_ROOT = Path(__file__).resolve().parent
_DEFAULT_MATH_ROOT = _PACKAGE_ROOT / "contracts_math"

# Legacy dialect used by math `relationships:` entries.
_LEGACY_EDGE = re.compile(
    r"^(?P<urn>urn:math:contract:(?P<name>[A-Za-z0-9_]+):(?P<version>v(?:[0-9][0-9.]*|\*)))"
    r"(?:\s+serves\s+as\s+(?P<label>.*))?$"
)
# Canonical identifier owned by a math contract.
_MATH_ID = re.compile(r"^urn:omega:math:(?P<name>[a-z0-9_.-]+):v[0-9][0-9.]*$")

# Controlled relation vocabulary. The original prose is always preserved in `note`,
# so classification is lossless and reversible.
RELATION_PROVIDES = "provides_structure"
RELATION_DEFINES = "defines_component"
RELATION_UNDERLYING = "underlying_object"
RELATION_PARAMETER = "parameter_role"
RELATION_UNCLASSIFIED = "related_to"

RELATION_VOCABULARY = (
    RELATION_PROVIDES,
    RELATION_DEFINES,
    RELATION_UNDERLYING,
    RELATION_PARAMETER,
    RELATION_UNCLASSIFIED,
)


def camel_to_snake(name: str) -> str:
    """Convert a legacy CamelCase contract name to the corpus snake_case form.

    Handles acronym runs so `L1Seminorm` -> `l1_seminorm` and `CDGAlgebra` ->
    `cdg_algebra` rather than splitting every capital.
    """
    s = re.sub(r"(.)([A-Z][a-z]+)", r"\1_\2", name)
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", s)
    return s.lower()


_ARTICLES = ("the", "a", "an", "its", "this")


def classify_relation(label: str | None) -> str:
    """Map a prose edge label onto the controlled relation vocabulary.

    Verb-led labels name an action the target performs for the source
    (`provides ...`, `defines ...`, `underlying ...`). Noun-led labels instead
    name the role the target plays in the source (`coefficient field`, `matrix
    structure`), which is `parameter_role`. Only an absent or empty label is
    genuinely unclassified.

    The original prose is preserved on the edge, so this classification is
    lossless.
    """
    if not label or not label.strip():
        return RELATION_UNCLASSIFIED
    tokens = [t for t in re.split(r"[\s_]+", label.strip().lower()) if t]
    while tokens and tokens[0] in _ARTICLES:
        tokens.pop(0)
    if not tokens:
        return RELATION_UNCLASSIFIED
    stem = tokens[0]
    if stem.startswith("provide"):
        return RELATION_PROVIDES
    if stem.startswith("defin"):
        return RELATION_DEFINES
    if stem.startswith("underlying"):
        return RELATION_UNDERLYING
    return RELATION_PARAMETER


@dataclass(frozen=True)
class MathEdge:
    source_relpath: str
    target_legacy_urn: str
    target_legacy_name: str
    target_legacy_version: str
    resolved_target: str | None
    relation: str
    note: str


@dataclass
class EdgeResolutionReport:
    authority_effect: str = "None"
    math_root: str = ""
    math_contract_count: int = 0
    indexed_math_ids: int = 0
    total_edges: int = 0
    resolved_edges: int = 0
    unresolved_edges: int = 0
    files_with_edges: int = 0
    relation_counts: dict[str, int] = field(default_factory=dict)
    unresolved_targets: dict[str, int] = field(default_factory=dict)
    nonclaims: tuple[str, ...] = (
        "Edge resolution is a measurement, not a proof of mathematical dependency",
        "Classification preserves the original prose; it does not reinterpret it",
        "This report mutates no contract",
        "Resolvability does not imply the cited contract is correct",
    )

    @property
    def resolution_rate(self) -> float:
        if not self.total_edges:
            return 0.0
        return self.resolved_edges / self.total_edges

    def to_markdown(self) -> str:
        lines = [
            "# Math contract edge-resolution report (Phase 1)",
            "",
            f"**AuthorityEffect:** `{self.authority_effect}`",
            f"**Math root:** `{self.math_root}`",
            "",
            "## Counts",
            "",
            "| Metric | Value |",
            "| --- | ---: |",
            f"| Math contracts scanned | {self.math_contract_count} |",
            f"| Indexed `urn:omega:math:*` ids | {self.indexed_math_ids} |",
            f"| Files carrying legacy edges | {self.files_with_edges} |",
            f"| Total legacy edges | {self.total_edges} |",
            f"| Resolved to a real contract | {self.resolved_edges} |",
            f"| Unresolved (dangling) | {self.unresolved_edges} |",
            f"| Resolution rate | {self.resolution_rate:.1%} |",
            "",
            "## Relation classification",
            "",
            "| Relation | Edges |",
            "| --- | ---: |",
        ]
        for rel in RELATION_VOCABULARY:
            lines.append(f"| `{rel}` | {self.relation_counts.get(rel, 0)} |")
        lines.extend(["", "## Unresolved targets", ""])
        if not self.unresolved_targets:
            lines.append("_None. Every legacy target resolved._")
        else:
            lines.append(
                f"{len(self.unresolved_targets)} distinct targets have no owning "
                "contract. Each is a contract that is cited but does not exist."
            )
            lines.extend(
                [
                    "",
                    "| Legacy name | Expected id | Citations |",
                    "| --- | --- | ---: |",
                ]
            )
            for name, count in sorted(
                self.unresolved_targets.items(), key=lambda kv: (-kv[1], kv[0])
            ):
                lines.append(
                    f"| `{name}` | `urn:omega:math:{camel_to_snake(name)}` | {count} |"
                )
        lines.extend(["", "## Nonclaims", ""])
        for n in self.nonclaims:
            lines.append(f"- {n}")
        lines.extend(["", "**AuthorityEffect: `None`.**", ""])
        return "\n".join(lines)


def iter_math_contracts(math_root: Path) -> list[Path]:
    if not math_root.is_dir():
        return []
    return sorted(p for p in math_root.rglob("*.yaml") if p.is_file())


def _load_yaml(path: Path) -> Mapping[str, Any] | None:
    try:
        import yaml  # type: ignore
    except Exception:
        return None
    try:
        loaded = yaml.safe_load(path.read_text(encoding="utf-8", errors="replace"))
    except Exception:
        return None
    return loaded if isinstance(loaded, Mapping) else None


def build_math_id_index(
    docs: Iterable[tuple[Path, Mapping[str, Any]]],
) -> dict[tuple[str, str], str]:
    """Index ``(snake_case name, version)`` to the exact owned math URN."""
    index: dict[tuple[str, str], str] = {}
    for _path, doc in docs:
        raw = doc.get("contract_id")
        if not isinstance(raw, str):
            continue
        m = _MATH_ID.match(raw.strip().strip('"'))
        if m:
            owned = raw.strip().strip('"')
            version = owned.rsplit(":", 1)[1]
            index.setdefault((m.group("name"), version), owned)
    return index


def _relationship_entries(doc: Mapping[str, Any]) -> list[str]:
    rel = doc.get("relationships")
    if isinstance(rel, list):
        return [e for e in rel if isinstance(e, str)]
    return []


def extract_edges(
    relpath: str,
    doc: Mapping[str, Any],
    index: Mapping[tuple[str, str], str],
) -> list[MathEdge]:
    edges: list[MathEdge] = []
    for entry in _relationship_entries(doc):
        m = _LEGACY_EDGE.match(entry.strip())
        if not m:
            continue
        legacy_name = m.group("name")
        legacy_version = m.group("version")
        label = (m.group("label") or "").strip()
        snake = camel_to_snake(legacy_name)
        edges.append(
            MathEdge(
                source_relpath=relpath,
                target_legacy_urn=m.group("urn"),
                target_legacy_name=legacy_name,
                target_legacy_version=legacy_version,
                resolved_target=(
                    next(
                        (
                            urn
                            for (name, _version), urn in sorted(index.items())
                            if name == snake
                        ),
                        None,
                    )
                    if legacy_version == "v*"
                    else index.get((snake, legacy_version))
                ),
                relation=classify_relation(label),
                note=label,
            )
        )
    return edges


def build_report(
    math_root: Path | None = None,
) -> tuple[EdgeResolutionReport, list[MathEdge]]:
    math_root = math_root or _DEFAULT_MATH_ROOT
    paths = iter_math_contracts(math_root)
    docs: list[tuple[Path, Mapping[str, Any]]] = []
    for p in paths:
        doc = _load_yaml(p)
        if doc is not None:
            docs.append((p, doc))

    index = build_math_id_index(docs)

    all_edges: list[MathEdge] = []
    files_with_edges = 0
    for p, doc in docs:
        try:
            rel = p.relative_to(math_root).as_posix()
        except ValueError:
            rel = p.name
        edges = extract_edges(rel, doc, index)
        if edges:
            files_with_edges += 1
        all_edges.extend(edges)

    relation_counts: dict[str, int] = {}
    unresolved_targets: dict[str, int] = {}
    resolved = 0
    for e in all_edges:
        relation_counts[e.relation] = relation_counts.get(e.relation, 0) + 1
        if e.resolved_target:
            resolved += 1
        else:
            unresolved_targets[e.target_legacy_name] = (
                unresolved_targets.get(e.target_legacy_name, 0) + 1
            )

    report = EdgeResolutionReport(
        math_root=str(math_root),
        math_contract_count=len(docs),
        indexed_math_ids=len(index),
        total_edges=len(all_edges),
        resolved_edges=resolved,
        unresolved_edges=len(all_edges) - resolved,
        files_with_edges=files_with_edges,
        relation_counts=relation_counts,
        unresolved_targets=unresolved_targets,
    )
    return report, all_edges


def write_report_markdown(
    path: Path, report: EdgeResolutionReport | None = None
) -> EdgeResolutionReport:
    if report is None:
        report, _ = build_report()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(report.to_markdown(), encoding="utf-8")
    return report
