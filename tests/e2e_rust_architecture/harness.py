"""Pure Python 3.12 stdlib opaque-box analyzers for the `code/rust` 8-tier architecture E2E suite."""

from __future__ import annotations

import ast
import bisect
import contextlib
import hashlib
import json
import os
import posixpath
import re
import shlex
import subprocess
import tempfile
import time
import tomllib
from collections import deque
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

ENV_E2E_MODE = "OMEGA_E2E_MODE"
ENV_TARGET_ROOT = "OMEGA_E2E_TARGET_ROOT"

FEATURE_IDS: tuple[str, ...] = tuple(f"F{idx:02d}" for idx in range(1, 14))

TIER_RANKS: dict[str, int] = {
    "0": 0,
    "1a": 1,
    "1b": 2,
    "2": 3,
    "3": 4,
    "4": 5,
    "5": 6,
    "6": 7,
    "7": 8,
}

TIER_0_DIRS: tuple[str, ...] = ("core",)
TIER_0_ALLOWED_SUBDIRS: tuple[str, ...] = (
    "constants",
    "kernel",
    "types",
    "policy",
    "contracts",
    "measurement",
    "wire_primitives",
)

MATH_L1A_CRATES: tuple[str, ...] = (
    "combinatorics",
    "number_theory",
    "linear_algebra",
    "homotopy_type_theory",
    "category_theory",
    "homology",
    "information_theory",
    "operad_theory",
)

MATH_L1B_CRATES: tuple[str, ...] = (
    "higher_category_theory",
    "fusion_categories",
    "lie_theory",
    "holonomy",
    "sheaf_theory",
    "finite_probability",
    "mub",
)

MUB_L1B_SUBDIRS: tuple[str, ...] = ("n6_cover", "math", "systems")
MUB_BRIDGE_SUBDIR = "runtime_bridge"

SCIENCE_DOMAINS: tuple[str, ...] = (
    "physics",
    "chemistry",
    "biology",
    "economics",
    "machine_learning",
)

SCIENCE_ALLOWED_INTRA_EDGES: dict[str, set[str]] = {
    "chemistry": {"physics"},
    "biology": {"chemistry", "physics"},
    "physics": set(),
    "economics": set(),
    "machine_learning": set(),
}

TIER_2_ROOT = "compute"
TIER_4_ROOT = "domains"
TIER_5_ROOT = "platform"
TIER_6_DIRS: tuple[str, ...] = ("governance", "tools")
TIER_7_DIRS: tuple[str, ...] = ("checks", "tests")

ALLOWED_STANDALONE_MANIFESTS: tuple[str, ...] = ("compute/solvers/zed/Cargo.toml",)

MUB_SHARED_PREREQ_ALLOWLIST: tuple[str, ...] = (
    "math/lie_theory/heisenberg.rs",
    "math/lie_theory/weyl_operators.rs",
    "math/number_theory/cyclotomic.rs",
    "math/number_theory/cyclotomic_field.rs",
    "math/number_theory/cyclotomic_carrier_tower.rs",
    "math/number_theory/cyclotomic28.rs",
    "math/number_theory/cyclotomic44.rs",
    "math/number_theory/cyclotomic52.rs",
    "math/number_theory/cyclotomic120.rs",
    "math/number_theory/cyclotomic_integer.rs",
    "math/number_theory/cyclotomic_ordered.rs",
    "core/contracts/mub_domain_ownership.rs",
    "core/certifiers/mathematical_claim.rs",
    "compute/certifiers/mathematical_claim.rs",
    "checks/checks_g02/tests/test_lean_receipts.rs",
)

MUB_EXEMPT_PREFIXES: tuple[str, ...] = (
    "core/contracts/corpus/",
    "governance/",
    "wdp/prime_algos/",
    "domains/wdp/prime_algos/",
)

MUB_N6_FORBIDDEN_TOKENS: tuple[str, ...] = (
    "f" + "32",
    "f" + "64",
    "as f" + "32",
    "as f" + "64",
    "std::os::" + "unix",
)

PINNED_PRESERVATION_SPECS: dict[str, dict[str, Any]] = {
    "anomalon/omega_engine_operations/operations/cicd/receipts": {
        "file_count": 55,
        "total_bytes": 1202127,
        "manifest_sha256": "d9de0c38e1de7c036e0132a564b342a917aa4d352cbbe71edbbf6da1d1fc582c",
        "fast": True,
    },
    "dag/derivations/**/lean_receipts": {
        "file_count": 1083,
        "total_bytes": 11684170,
        "manifest_sha256": "ad1da2410aa7d16a737276db1a112774ae4c2471182fea798e2569cfb9934ba4",
        "fast": True,
    },
    "governance/rust/retired": {
        "file_count": 573,
        "total_bytes": 34105293,
        "manifest_sha256": "ae541dd295afffaeea4ff54bb4af5bbc7211a1e1146a03c1165ed82bc11c9b38",
        "fast": True,
    },
    "governance/rust/history": {
        "file_count": 2,
        "total_bytes": 856598,
        "manifest_sha256": "43180b9979767f4a07666591a19d6ef7840f72ec1fb998ef9baa785804b24252",
        "fast": True,
    },
    "governance/rust/manifests": {
        "file_count": 6,
        "total_bytes": 3213936,
        "manifest_sha256": "9891f446acc7a9630a9cd9d96ffc9a7c3c65fe0ba379bf6ca25cfdf5dca324f3",
        "fast": True,
    },
    "code/rust/tests/mub/artifacts/*.json": {
        "file_count": 7,
        "total_bytes": 247288,
        "manifest_sha256": "e1f411b8d2ffa98d9fa956107f4425a21e9b935bb372edb08a24aaa1ff17f690",
        "fast": True,
    },
    "experiments/pfp": {
        "file_count": 35956,
        "total_bytes": 1718459074,
        "manifest_sha256": "1e5f648467a466bbf91a33d7478bf53c315557129df644003556ac17a2d3751b",
        "fast": False,
    },
    "experiments/chalmers": {
        "file_count": 203,
        "total_bytes": 7026696,
        "manifest_sha256": "c4b8144cd20bca243a9ce1f876b12c24916a6adbc2e4d633f961eccc30c8e662",
        "fast": False,
    },
    "atlas/papers/000..006": {
        "file_count": 9376,
        "total_bytes": 428504252,
        "manifest_sha256": "da539cb239d76b10177519a5dec7cdd5cfdd5e506fca3ea5e5e14f6520b4a6f9",
        "fast": False,
    },
}


@dataclass(frozen=True)
class PrimitiveSpec:
    """Declarative specification for canonical primitive ownership and item matching."""

    family: str
    owners: tuple[str, ...]
    kinds: tuple[str, ...]
    symbol_re: re.Pattern[str]
    excluded_names: frozenset[str] = frozenset()
    n6_cover_dto_paths: tuple[str, ...] = ()


CANONICAL_PRIMITIVE_SPECS: dict[str, PrimitiveSpec] = {
    "exact_rat": PrimitiveSpec(
        family="exact_rat",
        owners=("math/number_theory/", "core/kernel/"),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(r"^ExactRat$"),
        n6_cover_dto_paths=("math/mub/n6_cover_tree.rs", "math/mub/n6_cover/n6_cover_tree.rs"),
    ),
    "rational": PrimitiveSpec(
        family="rational",
        owners=("math/number_theory/",),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(r"^Rational$"),
    ),
    "interval": PrimitiveSpec(
        family="interval",
        owners=("math/number_theory/", "core/kernel/"),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(r"^(?:Interval|RationalInterval)$"),
        n6_cover_dto_paths=(
            "math/mub/n6_dita_witness.rs",
            "math/mub/n6_cover/n6_dita_witness.rs",
        ),
    ),
    "cyclotomic": PrimitiveSpec(
        family="cyclotomic",
        owners=("math/number_theory/",),
        kinds=("struct", "enum", "type", "trait"),
        symbol_re=re.compile(r"^(?:Cyc\d+|Cyclo\d+|Cyclotomic[A-Za-z0-9_]*)$"),
        excluded_names=frozenset({"Cyclotomic120Status", "Cyclotomic120ControlReport"}),
    ),
    "gaussian_rat": PrimitiveSpec(
        family="gaussian_rat",
        owners=("math/number_theory/",),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(r"^(?:GaussianRat|GaussianRational)$"),
    ),
    "eisenstein_rat": PrimitiveSpec(
        family="eisenstein_rat",
        owners=("math/number_theory/",),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(r"^(?:EisensteinRat|EisensteinInt|Eisenstein|EisensteinMatrix\w*)$"),
    ),
    "gf2": PrimitiveSpec(
        family="gf2",
        owners=("math/number_theory/",),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(
            r"^(?:Gf2Row|Gf2Matrix|GF2Matrix|F2Matrix|F2MatrixWire|F2Vector|"
            r"F2Rref|F2AffineSpace|F2Span|Gf2BoundaryMatrix|F2ParitySystem|F2)$"
        ),
    ),
    "gcd": PrimitiveSpec(
        family="gcd",
        owners=("math/number_theory/",),
        kinds=("fn",),
        symbol_re=re.compile(r"^gcd(?:_[a-z0-9_]+)?$"),
    ),
    "basic_matrix": PrimitiveSpec(
        family="basic_matrix",
        owners=("math/linear_algebra/",),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(r"^BasicMatrix$"),
    ),
    "exact_matrix": PrimitiveSpec(
        family="exact_matrix",
        owners=("math/linear_algebra/",),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(r"^(?:ExactMatrix|RationalMatrix)$"),
    ),
    "rref": PrimitiveSpec(
        family="rref",
        owners=("math/linear_algebra/", "math/number_theory/gf2.rs"),
        kinds=("fn", "struct", "enum", "type"),
        symbol_re=re.compile(r"^(?:rref|row_reduce)(?:_[a-z0-9_]+)?$|^RowReduced$"),
    ),
    "bareiss": PrimitiveSpec(
        family="bareiss",
        owners=("math/linear_algebra/",),
        kinds=("fn", "struct", "enum", "type"),
        symbol_re=re.compile(r"^bareiss(?:_[a-z0-9_]+)?$|^Bareiss[A-Za-z0-9_]*$"),
    ),
    "smith_normal_form": PrimitiveSpec(
        family="smith_normal_form",
        owners=("math/linear_algebra/",),
        kinds=("fn", "struct", "enum", "type"),
        symbol_re=re.compile(
            r"^(?:SmithNormalForm|SmithDiagonal|SmithRankInfo|SmithState|"
            r"smith_normal_form[a-z0-9_]*|compute_smith_normal_form[a-z0-9_]*|"
            r"invariant_factors|smith_invariant_factors[a-z0-9_]*|smith|snf(?:_random)?)$"
        ),
        excluded_names=frozenset({"snf_banned_word", "compute_smith_gauge_classes"}),
    ),
    "dot": PrimitiveSpec(
        family="dot",
        owners=("math/linear_algebra/", "math/number_theory/gf2.rs"),
        kinds=("fn",),
        symbol_re=re.compile(r"^(?:dot|dot_product|dot_exact|exact_dot|dot_dense|dot_q|dot_z|dot_b)$"),
    ),
    "simplicial_complex": PrimitiveSpec(
        family="simplicial_complex",
        owners=("math/homology/",),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(r"^SimplicialComplex$"),
    ),
    "chain_complex": PrimitiveSpec(
        family="chain_complex",
        owners=("math/homology/",),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(r"^ChainComplex$"),
    ),
    "cochain_complex": PrimitiveSpec(
        family="cochain_complex",
        owners=("math/homology/",),
        kinds=("struct", "enum", "type"),
        symbol_re=re.compile(r"^CochainComplex$"),
    ),
    "pyjson": PrimitiveSpec(
        family="pyjson",
        owners=("core/", "checks/common/"),
        kinds=("mod",),
        symbol_re=re.compile(r"^(?:pyjson|jsonw|jsonx)$"),
    ),
}


class E2EHarnessError(Exception):
    """Base error for E2E architecture verification harness."""


class TargetResolutionError(E2EHarnessError):
    """Raised when the repository root or execution mode cannot be resolved."""


class EmptyScanError(E2EHarnessError):
    """Raised when a required source or manifest scan matches zero files."""


class CargoCommandError(E2EHarnessError):
    """Raised when a Cargo command fails or produces invalid metadata."""


@dataclass(frozen=True)
class WorkspaceCrate:
    """Parsed metadata for a Cargo workspace member package."""

    name: str
    manifest_rel: str
    crate_dir_rel: str
    edition: str
    license: str | None
    inherits_workspace_lints: bool
    is_workspace_member: bool
    is_default_member: bool

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class WorkspaceCargoInfo:
    """Parsed Cargo workspace graph and crate lookup tables."""

    rust_root: Path
    members: tuple[str, ...]
    default_members: tuple[str, ...]
    workspace_dependencies: dict[str, Any]
    workspace_lints: dict[str, Any]
    crates: tuple[WorkspaceCrate, ...]
    manifest_to_crate: dict[str, WorkspaceCrate]

    def to_dict(self) -> dict[str, Any]:
        return {
            "rust_root": str(self.rust_root),
            "members": list(self.members),
            "default_members": list(self.default_members),
            "crates": [c.to_dict() for c in self.crates],
        }


@dataclass(frozen=True)
class ManifestEdge:
    """A dependency edge declared in a Cargo.toml manifest."""

    source_crate: str
    source_manifest_rel: str
    target_crate: str
    target_manifest_rel: str | None
    dep_kind: str
    target_cfg: str | None

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class TierClassification:
    """Deterministic tier assignment for a crate path relative to `code/rust/`."""

    tier: str
    tier_rank: int
    subtier: str | None
    science_domain: str | None
    is_bridge: bool
    reason: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class TierViolation:
    """A violation of the 8-tier inward dependency or classification contract."""

    rule_id: str
    source_crate: str
    source_tier: str
    target_crate: str
    target_tier: str
    dep_kind: str
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class RustScannerHit:
    """A source, manifest, containment, encoding, or naming finding."""

    category: str
    file_rel: str
    line_no: int
    symbol_or_token: str
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class DirectoryMoveRow:
    """One parsed row from `code/rust/math/directory_moves.tsv`."""

    line_no: int
    old: str
    new: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class DirectoryMovesReport:
    """Validation result for `code/rust/math/directory_moves.tsv`."""

    valid: bool
    rows: tuple[DirectoryMoveRow, ...]
    errors: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "valid": self.valid,
            "rows": [r.to_dict() for r in self.rows],
            "errors": list(self.errors),
        }


@dataclass(frozen=True)
class GovernanceVerifyReport:
    """Validation result for `governance/policy.json`, `baseline.json`, and `records/`."""

    valid: bool
    records_checked: int
    conflicts: tuple[str, ...]
    errors: tuple[str, ...]
    stale_baseline_entries: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class ConsumerCheckResult:
    """Validation result for a downstream consumer integration."""

    consumer: str
    valid: bool
    errors: tuple[str, ...]
    details: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class TreeManifest:
    """Deterministic SHA-256 manifest of a preserved file set."""

    root_rel: str
    file_count: int
    total_bytes: int
    manifest_sha256: str
    entries: tuple[tuple[str, int, str], ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "root_rel": self.root_rel,
            "file_count": self.file_count,
            "total_bytes": self.total_bytes,
            "manifest_sha256": self.manifest_sha256,
            "entries": [[rel, size, digest] for rel, size, digest in self.entries],
        }


@dataclass(frozen=True)
class PreservationDiff:
    """Comparison result against pinned Contract 4 preservation baselines."""

    valid: bool
    mismatches: tuple[str, ...]
    checked: dict[str, dict[str, Any]]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class CargoRunResult:
    """Captured output and timing of a Cargo command execution."""

    command: tuple[str, ...]
    cwd: str
    returncode: int
    stdout: str
    stderr: str
    duration_s: float

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


_RUST_LEX_TOKEN_RE = re.compile(
    r"//[^\n]*|/\*|(?<![A-Za-z0-9_])(?:(?:br|cr|r)#*\"|[bc]?\"|"
    r"b?'(?:\\(?:x[0-9A-Fa-f]{2}|u\{[0-9A-Fa-f_]+\}|[nrt\\\'\"0])|[^'\\\n\r])')"
)
_BLOCK_COMMENT_TOKEN_RE = re.compile(r"/\*|\*/")
_STR_ESC_RE = re.compile(r'\\[\s\S]|"')
_NON_NEWLINE_RE = re.compile(r"[^\n]")

_CFG_OR_TEST_START_RE = re.compile(
    r"#\s*(?P<bang>!)?\s*\[\s*(?:cfg\s*\(|cfg_attr\s*\(|(?:[A-Za-z0-9_]+\s*::\s*)*test\b)"
)
_ATTR_START_RE = re.compile(r"#\s*!?\s*\[")

_PATH_ATTR_RE = re.compile(r"#\s*\[\s*path\s*=")
_CFG_ATTR_START_RE = re.compile(r"#\s*\[\s*cfg_attr\s*\(")
_CFG_ATTR_PATH_ARG_RE = re.compile(r"(?<![A-Za-z0-9_])path\s*=")
_INCLUDE_MACRO_RE = re.compile(r"\b(?P<macro>include|include_str|include_bytes)\s*!\s*(?P<delim>[\(\[\{])")
_CFG_TEST_MOD_DECL_RE = re.compile(
    r"(?:pub(?:\s*\([^)]*\)\s*|\s+))?mod\s+(?:r#)?(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s*;"
)
_MOD_DECL_OR_INLINE_RE = re.compile(
    r"(?:pub(?:\s*\([^)]*\)\s*|\s+))?mod\s+(?:r#)?(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s*(?P<delim>[;{])"
)

_DECL_KEYWORD_RE = re.compile(
    r"\b(?P<kind>struct|enum|union|type|trait|mod|fn)\s+(?:r#)?(?P<name>[A-Za-z_][A-Za-z0-9_]*)\b"
)
_LEADING_PUB_VIS_RE = re.compile(r"^pub(?:\s*\([^)]*\))?(?:\s+|$)")
_ITEM_QUALIFIER_WORDS: frozenset[str] = frozenset({"default", "const", "async", "unsafe", "extern"})
_PRIMITIVE_PREFILTER_RE = re.compile(
    r"\b(?:ExactRat|Rational|Interval|RationalInterval|Cyc\d+|Cyclo\d+|Cyclotomic\w*|"
    r"GaussianRat|GaussianRational|Eisenstein\w*|Gf2\w*|GF2Matrix|"
    r"F2(?:Matrix|Vector|Rref|AffineSpace|Span|ParitySystem|MatrixWire)?|"
    r"gcd(?:_\w+)?|BasicMatrix|ExactMatrix|RationalMatrix|rref\w*|row_reduce\w*|RowReduced|"
    r"bareiss\w*|Bareiss\w*|Smith\w*|smith\w*|compute_smith_normal_form\w*|snf(?:_random)?|"
    r"invariant_factors|dot\w*|exact_dot|"
    r"SimplicialComplex|ChainComplex|CochainComplex|pyjson|jsonw|jsonx)\b"
)

_MUB_TOKEN_RE = re.compile(r"mub")
_MUB_DECL_NAME_RE = re.compile(r"mub", re.IGNORECASE)
_MUB_CONST_AND_MACRO_RE = re.compile(
    r"(?:^|[;{}])\s*(?:pub(?:\s*\([^)]*\)\s*|\s+))?"
    r"(?:(?:const\s+(?!(?:fn|unsafe|extern|trait)\b)|static\s+(?:mut\s+)?)"
    r"(?:r#)?(?P<const_name>[A-Za-z_][A-Za-z0-9_]*)\b"
    r"|macro_rules\s*!\s*(?:r#)?(?P<macro_name>[A-Za-z_][A-Za-z0-9_]*)\b)"
)

_LOWERCASE_NAME_RE = re.compile(r"^[a-z0-9_.-]+$")
_ALLOWED_UPPERCASE_FILENAMES: frozenset[str] = frozenset(
    {
        "README.md",
        "ARCHITECTURE.md",
        "DESIGN.md",
        "TEST_INFRA.md",
        "TEST_READY.md",
        "Cargo.toml",
        "Cargo.lock",
        "Makefile",
        "LICENSE",
        "LICENSE.md",
        "LICENSE-APACHE",
        "LICENSE-MIT",
        "CACHEDIR.TAG",
        ".gitignore",
        ".gitattributes",
    }
)
_UPPERCASE_MD_DOC_RE = re.compile(r"^[A-Z0-9_]+\.md$")
_BINARY_EXTENSIONS: frozenset[str] = frozenset(
    {
        ".png",
        ".jpg",
        ".jpeg",
        ".gif",
        ".ico",
        ".uf2",
        ".wasm",
        ".bin",
        ".zip",
        ".pdf",
        ".gz",
        ".tar",
        ".pyc",
        ".pyo",
    }
)

_STANDARD_VALID_LICENSES = frozenset({"Apache-2.0", "MIT", "Zlib", "Unicode-3.0", "Unlicense", "0BSD"})


def discover_repo_root(start: Path | None = None) -> Path:
    """Walk upward from `start` or this file until `PROJECT.md` and `code/rust/Cargo.toml` exist."""
    origin = (start if start is not None else Path(__file__)).resolve()
    if origin.is_file():
        origin = origin.parent
    for candidate in (origin, *origin.parents):
        if (candidate / "PROJECT.md").is_file() and (candidate / "code/rust/Cargo.toml").is_file():
            return candidate
    raise TargetResolutionError(f"Could not discover repository root starting from {origin}")


def get_execution_mode(mode: str | None = None) -> str:
    """Resolve and validate E2E execution mode (`live` or `fixture`)."""
    raw = os.environ.get(ENV_E2E_MODE, "live") if mode is None else mode
    normalized = raw.strip().lower()
    if normalized not in {"live", "fixture"}:
        raise ValueError(f"Unsupported E2E execution mode {raw!r}; expected 'live' or 'fixture'")
    return normalized


@contextlib.contextmanager
def target_repo_context(
    mode: str | None = None,
    *,
    target_root: Path | None = None,
    generate_lockfile: bool = True,
) -> Iterator[Path]:
    """Yield either the live repository root or an isolated clean synthetic target repository."""
    resolved_mode = get_execution_mode(mode)
    if resolved_mode == "live":
        if target_root is not None:
            root = target_root.resolve()
        else:
            env_root = os.environ.get(ENV_TARGET_ROOT, "").strip()
            root = Path(env_root).resolve() if env_root else discover_repo_root()
        if not (root / "code/rust/Cargo.toml").is_file():
            raise TargetResolutionError(f"Target repo missing code/rust/Cargo.toml: {root}")
        yield root
        return

    if __package__:
        from .fixtures import build_clean_target_repo
    else:
        from fixtures import build_clean_target_repo

    with tempfile.TemporaryDirectory(prefix="omega_e2e_target_") as tmp_dir:
        tmp_path = Path(tmp_dir).resolve()
        build_clean_target_repo(tmp_path, generate_lockfile=generate_lockfile)
        yield tmp_path


def _read_utf8_no_bom(path: Path) -> str:
    if not path.is_file():
        raise FileNotFoundError(f"Expected file does not exist: {path}")
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM forbidden in {path}")
    return raw.decode("utf-8")


def load_toml_strict(path: Path) -> dict[str, Any]:
    """Read and parse TOML strictly as UTF-8 without BOM."""
    return tomllib.loads(_read_utf8_no_bom(path))


def load_json_strict(path: Path) -> Any:
    """Read and parse JSON strictly as UTF-8 without BOM."""
    return json.loads(_read_utf8_no_bom(path))


def collect_rs_files(
    rust_root: Path,
    *,
    exclude_target: bool = True,
    require_nonempty: bool = True,
) -> list[Path]:
    """Deterministically collect `.rs` files under `rust_root`, pruning `target/`."""
    found: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(rust_root):
        dirnames[:] = sorted(d for d in dirnames if not (exclude_target and d == "target"))
        base = Path(dirpath)
        for name in sorted(filenames):
            if name.endswith(".rs"):
                found.append(base / name)
    found.sort()
    if require_nonempty and not found:
        raise EmptyScanError(f"No .rs files found under {rust_root}")
    return found


def collect_cargo_manifests(
    rust_root: Path,
    *,
    exclude_target: bool = True,
    require_nonempty: bool = True,
) -> list[Path]:
    """Deterministically collect `Cargo.toml` files under `rust_root`, pruning `target/`."""
    found: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(rust_root):
        dirnames[:] = sorted(d for d in dirnames if not (exclude_target and d == "target"))
        if "Cargo.toml" in filenames:
            found.append(Path(dirpath) / "Cargo.toml")
    found.sort()
    if require_nonempty and not found:
        raise EmptyScanError(f"No Cargo.toml files found under {rust_root}")
    return found


def collect_all_toml_and_lock_files(
    rust_root: Path,
    *,
    exclude_target: bool = True,
) -> tuple[list[Path], list[Path]]:
    """Collect all `.toml` / `Cargo.toml.*` and `.lock` files under `rust_root`."""
    tomls: list[Path] = []
    locks: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(rust_root):
        dirnames[:] = sorted(d for d in dirnames if not (exclude_target and d == "target"))
        base = Path(dirpath)
        for name in sorted(filenames):
            if name.endswith(".toml") or ".Cargo.toml" in name or name.startswith("Cargo.toml."):
                tomls.append(base / name)
            elif name.endswith(".lock") or ".Cargo.lock" in name:
                locks.append(base / name)
    tomls.sort()
    locks.sort()
    return tomls, locks


def _norm_member_rel(raw_entry: str) -> str:
    norm = posixpath.normpath(raw_entry.strip().replace("\\", "/").rstrip("/"))
    return "" if norm == "." else norm


def _parse_crate_manifest(
    manifest_path: Path,
    rust_root: Path,
    *,
    is_member: bool,
    default_member_set: set[str],
) -> WorkspaceCrate:
    data = load_toml_strict(manifest_path)
    pkg = data.get("package")
    if not isinstance(pkg, dict) or not isinstance(pkg.get("name"), str):
        raise E2EHarnessError(f"Manifest missing [package].name: {manifest_path}")
    lints = data.get("lints")
    inherits = isinstance(lints, dict) and lints.get("workspace") is True
    rust_resolved = rust_root.resolve()
    mf_resolved = manifest_path.resolve()
    manifest_rel = mf_resolved.relative_to(rust_resolved).as_posix()
    crate_dir_rel = mf_resolved.parent.relative_to(rust_resolved).as_posix()
    if crate_dir_rel == ".":
        crate_dir_rel = ""
    license_val = pkg.get("license")
    return WorkspaceCrate(
        name=pkg["name"],
        manifest_rel=manifest_rel,
        crate_dir_rel=crate_dir_rel,
        edition=str(pkg.get("edition", "2021")),
        license=str(license_val) if isinstance(license_val, str) else None,
        inherits_workspace_lints=inherits,
        is_workspace_member=is_member,
        is_default_member=(crate_dir_rel in default_member_set),
    )


def parse_workspace_cargo(rust_root: Path) -> WorkspaceCargoInfo:
    """Parse `code/rust/Cargo.toml` and all expanded workspace member manifests."""
    rust_resolved = rust_root.resolve()
    root_manifest = rust_resolved / "Cargo.toml"
    root_data = load_toml_strict(root_manifest)
    ws = root_data.get("workspace")
    if not isinstance(ws, dict):
        raise E2EHarnessError(f"Root Cargo.toml missing [workspace]: {root_manifest}")

    raw_members = ws.get("members", [])
    if not isinstance(raw_members, list):
        raise E2EHarnessError(f"[workspace].members must be a list in {root_manifest}")
    exclude_set = {_norm_member_rel(str(x)) for x in ws.get("exclude", [])}
    default_members = tuple(_norm_member_rel(str(x)) for x in ws.get("default-members", []))
    default_member_set = set(default_members)

    member_dirs: list[Path] = []
    seen_dirs: set[str] = set()
    for entry in raw_members:
        pattern = str(entry).strip().rstrip("/")
        if any(ch in pattern for ch in "*?["):
            matched = sorted(
                p.resolve() for p in rust_resolved.glob(pattern) if p.is_dir() and (p / "Cargo.toml").is_file()
            )
            if not matched:
                raise E2EHarnessError(f"Workspace member glob matched zero crates: {pattern}")
            candidates = matched
        else:
            cand = (rust_resolved / pattern).resolve()
            if not cand.is_relative_to(rust_resolved):
                raise E2EHarnessError(f"Workspace member escapes code/rust/: {entry}")
            if not (cand / "Cargo.toml").is_file():
                raise E2EHarnessError(f"Workspace member missing Cargo.toml: {pattern}")
            candidates = [cand]
        for cand in candidates:
            if not cand.is_relative_to(rust_resolved):
                raise E2EHarnessError(f"Workspace member escapes code/rust/: {cand}")
            rel_dir = cand.relative_to(rust_resolved).as_posix()
            if rel_dir == ".":
                rel_dir = ""
            if rel_dir in exclude_set or rel_dir in seen_dirs:
                continue
            seen_dirs.add(rel_dir)
            member_dirs.append(cand)

    crates: list[WorkspaceCrate] = []
    manifest_to_crate: dict[str, WorkspaceCrate] = {}
    seen_names: dict[str, str] = {}
    for member_dir in member_dirs:
        mf_path = member_dir / "Cargo.toml"
        crate = _parse_crate_manifest(
            mf_path,
            rust_root,
            is_member=True,
            default_member_set=default_member_set,
        )
        if crate.name in seen_names:
            raise E2EHarnessError(
                f"Duplicate workspace package name {crate.name!r}: "
                f"{seen_names[crate.name]} vs {crate.manifest_rel}"
            )
        seen_names[crate.name] = crate.manifest_rel
        crates.append(crate)
        manifest_to_crate[crate.manifest_rel] = crate

    ws_deps = ws.get("dependencies", {})
    ws_lints = ws.get("lints", {})
    return WorkspaceCargoInfo(
        rust_root=rust_root.resolve(),
        members=tuple(c.crate_dir_rel for c in crates),
        default_members=default_members,
        workspace_dependencies=dict(ws_deps) if isinstance(ws_deps, dict) else {},
        workspace_lints=dict(ws_lints) if isinstance(ws_lints, dict) else {},
        crates=tuple(crates),
        manifest_to_crate=manifest_to_crate,
    )


def _infer_rust_root(manifest_path: Path, known_packages: Mapping[str, WorkspaceCrate]) -> Path | None:
    resolved_mf = manifest_path.resolve()
    for crate in known_packages.values():
        rel_parts = Path(crate.manifest_rel).parts
        if len(resolved_mf.parents) >= len(rel_parts):
            candidate_root = resolved_mf.parents[len(rel_parts) - 1]
            if (candidate_root / crate.manifest_rel).is_file():
                return candidate_root
    return None


def _resolve_dep_target(
    dep_alias: str,
    dep_spec: Any,
    manifest_path: Path,
    workspace_deps: Mapping[str, Any],
    known_packages: Mapping[str, WorkspaceCrate],
    dir_to_crate: Mapping[str, WorkspaceCrate],
    rust_root: Path | None,
) -> tuple[str, str | None] | None:
    if not isinstance(dep_spec, dict):
        return None
    if dep_spec.get("workspace") is True:
        ws_entry = workspace_deps.get(dep_alias)
        if not isinstance(ws_entry, dict):
            target_pkg = dep_spec.get("package", dep_alias)
            if isinstance(target_pkg, str) and target_pkg in known_packages:
                c = known_packages[target_pkg]
                return c.name, c.manifest_rel
            return None
        ws_pkg = ws_entry.get("package", dep_alias)
        ws_path = ws_entry.get("path")
        if isinstance(ws_path, str):
            norm_dir = Path(ws_path).as_posix().rstrip("/")
            if norm_dir in dir_to_crate:
                c = dir_to_crate[norm_dir]
                return c.name, c.manifest_rel
            if rust_root is not None:
                target_mf = (rust_root / norm_dir / "Cargo.toml").resolve()
                return str(ws_pkg), _safe_rel(target_mf, rust_root)
        if isinstance(ws_pkg, str) and ws_pkg in known_packages:
            c = known_packages[ws_pkg]
            return c.name, c.manifest_rel
        return None

    rel_path = dep_spec.get("path")
    if isinstance(rel_path, str):
        target_dir = (manifest_path.parent / rel_path).resolve()
        target_mf = target_dir / "Cargo.toml"
        pkg_name = dep_spec.get("package")
        if rust_root is not None:
            target_dir_rel = _safe_rel(target_dir, rust_root)
            if target_dir_rel is not None:
                norm_dir = target_dir_rel.rstrip("/")
                if norm_dir in dir_to_crate:
                    c = dir_to_crate[norm_dir]
                    return c.name, c.manifest_rel
            target_mf_rel = _safe_rel(target_mf, rust_root)
        else:
            target_mf_rel = None
        if not isinstance(pkg_name, str) and target_mf.is_file():
            with contextlib.suppress(ValueError, tomllib.TOMLDecodeError):
                t_data = load_toml_strict(target_mf)
                t_pkg = t_data.get("package", {})
                if isinstance(t_pkg, dict) and isinstance(t_pkg.get("name"), str):
                    pkg_name = t_pkg["name"]
        return (str(pkg_name) if pkg_name else dep_alias), target_mf_rel

    return None


def _safe_rel(path: Path, base: Path) -> str | None:
    try:
        rel = path.resolve().relative_to(base.resolve()).as_posix()
        return "" if rel == "." else rel
    except ValueError:
        return None


def extract_manifest_edges(
    manifest_path: Path,
    workspace_deps: dict[str, Any],
    known_packages: dict[str, WorkspaceCrate],
    *,
    rust_root: Path | None = None,
) -> list[ManifestEdge]:
    """Extract local/workspace dependency edges across normal, dev, build, and target sections."""
    data = load_toml_strict(manifest_path)
    pkg = data.get("package", {})
    source_crate = (
        str(pkg.get("name", manifest_path.parent.name))
        if isinstance(pkg, dict)
        else manifest_path.parent.name
    )
    eff_root = rust_root if rust_root is not None else _infer_rust_root(manifest_path, known_packages)
    source_rel = (
        _safe_rel(manifest_path, eff_root)
        if eff_root is not None
        else manifest_path.name
    ) or manifest_path.name
    dir_to_crate = {c.crate_dir_rel.rstrip("/"): c for c in known_packages.values()}

    edges: list[ManifestEdge] = []
    dep_sections: list[tuple[str | None, str, Any]] = [
        (None, kind, data.get(kind))
        for kind in ("dependencies", "dev-dependencies", "build-dependencies")
    ]
    target_tbl = data.get("target", {})
    if isinstance(target_tbl, dict):
        for cfg_name, cfg_body in sorted(target_tbl.items()):
            if isinstance(cfg_body, dict):
                for kind in ("dependencies", "dev-dependencies", "build-dependencies"):
                    dep_sections.append((str(cfg_name), kind, cfg_body.get(kind)))

    for target_cfg, dep_kind, table in dep_sections:
        if not isinstance(table, dict):
            continue
        for alias, spec in sorted(table.items()):
            resolved = _resolve_dep_target(
                str(alias),
                spec,
                manifest_path,
                workspace_deps,
                known_packages,
                dir_to_crate,
                eff_root,
            )
            if resolved is None:
                continue
            target_name, target_mf_rel = resolved
            edges.append(
                ManifestEdge(
                    source_crate=source_crate,
                    source_manifest_rel=source_rel,
                    target_crate=target_name,
                    target_manifest_rel=target_mf_rel,
                    dep_kind=dep_kind,
                    target_cfg=target_cfg,
                )
            )
    return edges


def check_crate_lints_inheritance(rust_root: Path, *, include_non_members: bool = False) -> list[str]:
    """Return sorted relative `Cargo.toml` paths missing `[lints] workspace = true`."""
    ws = parse_workspace_cargo(rust_root)
    missing: list[str] = [c.manifest_rel for c in ws.crates if not c.inherits_workspace_lints]
    if include_non_members:
        member_mfs = set(ws.manifest_to_crate)
        for mf in collect_cargo_manifests(rust_root, require_nonempty=False):
            rel = mf.relative_to(rust_root).as_posix()
            if rel == "Cargo.toml" or rel in member_mfs:
                continue
            data = load_toml_strict(mf)
            if "package" not in data:
                continue
            lints = data.get("lints")
            if not (isinstance(lints, dict) and lints.get("workspace") is True):
                missing.append(rel)
    return sorted(set(missing))


def run_cargo_metadata(
    rust_root: Path,
    *,
    locked: bool = True,
    no_deps: bool = False,
    manifest_rel: str = "Cargo.toml",
    timeout: int = 60,
) -> dict[str, Any]:
    """Execute `cargo metadata --offline` and parse JSON output cleanly."""
    cmd = ["cargo", "metadata", "--offline"]
    if locked:
        cmd.append("--locked")
    if no_deps:
        cmd.append("--no-deps")
    cmd.extend(["--format-version", "1", "--manifest-path", manifest_rel])

    env = dict(os.environ)
    env["CARGO_INCREMENTAL"] = "0"
    start = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=rust_root,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise CargoCommandError(f"Failed executing {' '.join(cmd)}: {exc}") from exc

    elapsed = time.monotonic() - start
    if proc.returncode != 0:
        raise CargoCommandError(
            f"cargo metadata exited {proc.returncode} ({elapsed:.2f}s): {proc.stderr.strip()}"
        )
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise CargoCommandError(f"Invalid JSON from cargo metadata: {exc}") from exc
    if not isinstance(parsed, dict):
        raise CargoCommandError("Expected JSON object from cargo metadata")
    return parsed


def run_cargo_cmd(
    rust_root: Path,
    args: Sequence[str],
    *,
    offline: bool = True,
    locked: bool = True,
    target_dir: Path | None = None,
    env_overrides: Mapping[str, str] | None = None,
    timeout: int = 120,
) -> CargoRunResult:
    """Execute a Cargo subcommand under `rust_root` with deterministic offline/debug defaults."""
    arg_list = list(args)
    cmd = ["cargo"]
    if arg_list:
        cmd.append(arg_list[0])
        rest = arg_list[1:]
        if offline and "--offline" not in rest:
            cmd.append("--offline")
        if locked and "--locked" not in rest and arg_list[0] not in {"generate-lockfile"}:
            cmd.append("--locked")
        cmd.extend(rest)

    env = dict(os.environ)
    env["CARGO_INCREMENTAL"] = "0"
    env["CARGO_PROFILE_DEV_DEBUG"] = "0"
    env["CARGO_PROFILE_TEST_DEBUG"] = "0"
    if target_dir is not None:
        env["CARGO_TARGET_DIR"] = str(target_dir)
    if env_overrides:
        env.update(env_overrides)

    start = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=rust_root,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise CargoCommandError(f"Failed running {' '.join(cmd)}: {exc}") from exc

    return CargoRunResult(
        command=tuple(cmd),
        cwd=str(rust_root),
        returncode=proc.returncode,
        stdout=proc.stdout,
        stderr=proc.stderr,
        duration_s=round(time.monotonic() - start, 4),
    )


def classify_tier(rel_under_rust_root: str) -> TierClassification:
    """Map a crate directory path under `code/rust/` to its target 8-tier classification."""
    norm = rel_under_rust_root.strip().replace("\\", "/").strip("/")
    if not norm:
        return TierClassification("unknown", -1, None, None, False, "empty path at code/rust root")

    parts = norm.split("/")
    head = parts[0]

    if head in TIER_0_DIRS:
        return TierClassification("0", TIER_RANKS["0"], None, None, False, "Tier 0 core substrate")

    if head == "math":
        if len(parts) < 2:
            return TierClassification("unknown", -1, None, None, False, "math root is not a crate")
        sub = parts[1]
        if sub == "mub":
            if len(parts) >= 3 and parts[2] == MUB_BRIDGE_SUBDIR:
                return TierClassification(
                    "5", TIER_RANKS["5"], "mub_bridge", None, True, "Tier 5 MUB runtime bridge leaf"
                )
            return TierClassification("1b", TIER_RANKS["1b"], "mub", None, False, "Tier 1b MUB math/systems")
        if sub in MATH_L1A_CRATES:
            return TierClassification("1a", TIER_RANKS["1a"], "1a", None, False, f"Tier 1a base math ({sub})")
        if sub in MATH_L1B_CRATES:
            return TierClassification("1b", TIER_RANKS["1b"], "1b", None, False, f"Tier 1b derived math ({sub})")
        return TierClassification("unknown", -1, None, None, False, f"unclassified math subdir {sub!r}")

    if head == TIER_2_ROOT:
        return TierClassification("2", TIER_RANKS["2"], None, None, False, "Tier 2 compute layer")

    if head == "sciences":
        if len(parts) >= 2 and parts[1] in SCIENCE_DOMAINS:
            domain = parts[1]
            return TierClassification("3", TIER_RANKS["3"], None, domain, False, f"Tier 3 science ({domain})")
        return TierClassification("unknown", -1, None, None, False, f"unclassified science path {norm!r}")

    if head == TIER_4_ROOT:
        return TierClassification("4", TIER_RANKS["4"], None, None, False, "Tier 4 domains layer")

    if head == TIER_5_ROOT:
        return TierClassification("5", TIER_RANKS["5"], None, None, False, "Tier 5 platform layer")

    if head in TIER_6_DIRS:
        return TierClassification("6", TIER_RANKS["6"], None, None, False, f"Tier 6 ({head})")

    if head in TIER_7_DIRS:
        return TierClassification("7", TIER_RANKS["7"], None, None, False, f"Tier 7 ({head})")

    return TierClassification("unknown", -1, None, None, False, f"legacy or unplaced path {norm!r}")


def _detect_dependency_cycles(
    nodes: Sequence[str],
    adjacency: Mapping[str, Sequence[str]],
) -> list[list[str]]:
    in_degree: dict[str, int] = dict.fromkeys(nodes, 0)
    for src in nodes:
        for dst in adjacency.get(src, ()):
            if dst in in_degree:
                in_degree[dst] += 1

    queue: deque[str] = deque(sorted(n for n, deg in in_degree.items() if deg == 0))
    visited = 0
    while queue:
        cur = queue.popleft()
        visited += 1
        for nxt in adjacency.get(cur, ()):
            if nxt in in_degree:
                in_degree[nxt] -= 1
                if in_degree[nxt] == 0:
                    queue.append(nxt)

    if visited == len(in_degree):
        return []

    cycle_nodes = sorted(n for n, deg in in_degree.items() if deg > 0)
    return [cycle_nodes]


def validate_tier_dag(
    rust_root: Path,
    *,
    include_dev_deps: bool = True,
    build_dep_policy: str = "allow_governance_only",
    allow_mub_bridge: bool = True,
) -> list[TierViolation]:
    """Validate strict inward tier DAG, science ordering, MUB constraints, and acyclicity."""
    if build_dep_policy not in {"ignore", "allow_governance_only", "strict_no_upward"}:
        raise ValueError(f"Unsupported build_dep_policy: {build_dep_policy!r}")

    ws = parse_workspace_cargo(rust_root)
    known_packages = {c.name: c for c in ws.crates}
    crate_tiers: dict[str, TierClassification] = {}
    violations: list[TierViolation] = []

    for crate in ws.crates:
        cls = classify_tier(crate.crate_dir_rel)
        crate_tiers[crate.name] = cls
        if cls.tier == "unknown":
            violations.append(
                TierViolation(
                    rule_id="unclassified_tier",
                    source_crate=crate.name,
                    source_tier="unknown",
                    target_crate="",
                    target_tier="",
                    dep_kind="package",
                    detail=f"{crate.manifest_rel}: {cls.reason}",
                )
            )
        if cls.is_bridge and not allow_mub_bridge:
            violations.append(
                TierViolation(
                    rule_id="disallowed_mub_bridge",
                    source_crate=crate.name,
                    source_tier=cls.tier,
                    target_crate="",
                    target_tier="",
                    dep_kind="package",
                    detail=f"MUB bridge disallowed at {crate.crate_dir_rel}",
                )
            )

    cycle_adj: dict[str, list[str]] = {c.name: [] for c in ws.crates}

    for crate in ws.crates:
        src_cls = crate_tiers[crate.name]
        edges = extract_manifest_edges(
            rust_root / crate.manifest_rel,
            ws.workspace_dependencies,
            known_packages,
            rust_root=rust_root,
        )
        for edge in edges:
            if edge.dep_kind == "dev-dependencies" and not include_dev_deps:
                continue
            if edge.dep_kind == "build-dependencies":
                if build_dep_policy == "ignore":
                    continue
                if build_dep_policy == "allow_governance_only" and edge.target_crate == "governance":
                    continue

            if edge.dep_kind in {"dependencies", "build-dependencies"} and edge.target_crate in cycle_adj:
                cycle_adj[crate.name].append(edge.target_crate)

            if edge.target_crate in crate_tiers:
                dst_cls = crate_tiers[edge.target_crate]
            elif edge.target_manifest_rel is not None:
                dst_dir = Path(edge.target_manifest_rel).parent.as_posix()
                dst_cls = classify_tier("" if dst_dir == "." else dst_dir)
            else:
                dst_cls = TierClassification("unknown", -1, None, None, False, "external or unresolved path")

            if dst_cls.tier == "unknown":
                violations.append(
                    TierViolation(
                        rule_id="unclassified_target_tier",
                        source_crate=crate.name,
                        source_tier=src_cls.tier,
                        target_crate=edge.target_crate,
                        target_tier="unknown",
                        dep_kind=edge.dep_kind,
                        detail=f"{crate.manifest_rel} depends on unclassified target {edge.target_crate}",
                    )
                )
                continue

            if src_cls.tier == "unknown":
                continue

            if src_cls.subtier == "mub" and (dst_cls.tier_rank >= TIER_RANKS["2"] or dst_cls.is_bridge):
                violations.append(
                    TierViolation(
                        rule_id="mub_upward_dep",
                        source_crate=crate.name,
                        source_tier=src_cls.tier,
                        target_crate=edge.target_crate,
                        target_tier=dst_cls.tier,
                        dep_kind=edge.dep_kind,
                        detail=f"MUB crate {crate.name} depends on Tier {dst_cls.tier} crate {edge.target_crate}",
                    )
                )
                continue

            if src_cls.tier_rank < dst_cls.tier_rank:
                if src_cls.tier == "0":
                    rule_id = "core_upward_inversion"
                elif src_cls.tier == "1a" and dst_cls.tier == "1b":
                    rule_id = "intra_math_inversion"
                else:
                    rule_id = "tier_inversion"
                violations.append(
                    TierViolation(
                        rule_id=rule_id,
                        source_crate=crate.name,
                        source_tier=src_cls.tier,
                        target_crate=edge.target_crate,
                        target_tier=dst_cls.tier,
                        dep_kind=edge.dep_kind,
                        detail=(
                            f"{crate.name} (Tier {src_cls.tier}) depends on "
                            f"{edge.target_crate} (Tier {dst_cls.tier}) via {edge.dep_kind}"
                        ),
                    )
                )
                continue

            if (
                src_cls.tier == "3"
                and dst_cls.tier == "3"
                and src_cls.science_domain != dst_cls.science_domain
            ):
                allowed_targets = SCIENCE_ALLOWED_INTRA_EDGES.get(src_cls.science_domain or "", set())
                if dst_cls.science_domain not in allowed_targets:
                    violations.append(
                        TierViolation(
                            rule_id="science_cross_domain_inversion",
                            source_crate=crate.name,
                            source_tier=src_cls.tier,
                            target_crate=edge.target_crate,
                            target_tier=dst_cls.tier,
                            dep_kind=edge.dep_kind,
                            detail=(
                                f"Disallowed science edge {src_cls.science_domain} -> "
                                f"{dst_cls.science_domain} ({crate.name} -> {edge.target_crate})"
                            ),
                        )
                    )

    for cycle_group in _detect_dependency_cycles([c.name for c in ws.crates], cycle_adj):
        violations.append(
            TierViolation(
                rule_id="dependency_cycle",
                source_crate=",".join(cycle_group),
                source_tier="cycle",
                target_crate=cycle_group[0],
                target_tier="cycle",
                dep_kind="dependencies",
                detail=f"Dependency cycle involving packages: {', '.join(cycle_group)}",
            )
        )

    return violations


def find_loose_root_rs(rust_root: Path) -> list[str]:
    """Return sorted filenames of loose `.rs` files directly at `code/rust/` root."""
    return sorted(p.name for p in rust_root.iterdir() if p.is_file() and p.suffix == ".rs")


def _blank_preserving_newlines(slice_str: str) -> str:
    if "\n" not in slice_str:
        return " " * len(slice_str)
    return _NON_NEWLINE_RE.sub(" ", slice_str)


def _unquote_rust_string(raw_token: str) -> str:
    if raw_token.startswith(("br", "cr")):
        prefix_end = raw_token.find('"')
        hashes = prefix_end - 2
        return raw_token[prefix_end + 1 : len(raw_token) - hashes - 1]
    if raw_token.startswith("r"):
        prefix_end = raw_token.find('"')
        hashes = prefix_end - 1
        return raw_token[prefix_end + 1 : len(raw_token) - hashes - 1]
    if raw_token.startswith(("b", "c")):
        return raw_token[2:-1]
    return raw_token[1:-1]


_CHAR_SIMPLE_ESCAPES: dict[str, str] = {
    "\\'": "'",
    '\\"': '"',
    "\\\\": "\\",
    "\\n": "\n",
    "\\r": "\r",
    "\\t": "\t",
    "\\0": "\0",
}


def _unescape_rust_char(raw_token: str) -> str | None:
    if not (raw_token.startswith("'") and raw_token.endswith("'") and len(raw_token) >= 3):
        return None
    inner = raw_token[1:-1]
    if len(inner) == 1:
        return inner
    if inner in _CHAR_SIMPLE_ESCAPES:
        return _CHAR_SIMPLE_ESCAPES[inner]
    if inner.startswith("\\x") and len(inner) == 4:
        try:
            raw_b = bytes.fromhex(inner[2:])
            return chr(raw_b[0]) if len(raw_b) == 1 else None
        except ValueError:
            return None
    if inner.startswith("\\u{") and inner.endswith("}"):
        hex_digits = inner[3:-1].replace("_", "")
        if not hex_digits:
            return None
        try:
            cp = int(hex_digits, 16)
        except ValueError:
            return None
        if 0 <= cp <= 0x10FFFF and not (0xD800 <= cp <= 0xDFFF):
            return chr(cp)
        return None
    return None


def _lex_rust_full(
    text: str,
) -> tuple[str, dict[int, tuple[int, str]], dict[int, tuple[int, str]]]:
    """Blank comments, strings, and char literals preserving newlines and exact offsets."""
    n = len(text)
    chunks: list[str] = []
    string_spans: dict[int, tuple[int, str]] = {}
    char_spans: dict[int, tuple[int, str]] = {}
    pos = 0

    while pos < n:
        match = _RUST_LEX_TOKEN_RE.search(text, pos)
        if match is None:
            chunks.append(text[pos:])
            break
        start = match.start()
        tok = match.group(0)
        if start > pos:
            chunks.append(text[pos:start])

        if tok.startswith("//"):
            chunks.append(" " * len(tok))
            pos = match.end()
            continue

        if tok == "/*":
            depth = 1
            cur = start + 2
            while depth > 0 and cur < n:
                bm = _BLOCK_COMMENT_TOKEN_RE.search(text, cur)
                if bm is None:
                    cur = n
                    break
                if bm.group(0) == "/*":
                    depth += 1
                else:
                    depth -= 1
                cur = bm.end()
            chunks.append(_blank_preserving_newlines(text[start:cur]))
            pos = cur
            continue

        if tok.endswith('"') and (tok.startswith(("r", "br", "cr"))):
            hashes = tok.count("#")
            closing = '"' + "#" * hashes
            close_idx = text.find(closing, match.end())
            end = n if close_idx == -1 else close_idx + len(closing)
            raw_lit = text[start:end]
            string_spans[start] = (end, _unquote_rust_string(raw_lit))
            chunks.append(_blank_preserving_newlines(raw_lit))
            pos = end
            continue

        if tok.endswith('"'):
            cur = match.end()
            end = n
            while cur < n:
                sm = _STR_ESC_RE.search(text, cur)
                if sm is None:
                    break
                if sm.group(0) == '"':
                    end = sm.end()
                    break
                cur = sm.end()
            raw_lit = text[start:end]
            string_spans[start] = (end, _unquote_rust_string(raw_lit))
            chunks.append(_blank_preserving_newlines(raw_lit))
            pos = end
            continue

        # Complete char or byte-char literal matched in C regex.
        ch_val = _unescape_rust_char(tok)
        if ch_val is not None:
            char_spans[start] = (match.end(), ch_val)
        chunks.append(_blank_preserving_newlines(tok))
        pos = match.end()

    return "".join(chunks), string_spans, char_spans


def _lex_rust_with_spans(text: str) -> tuple[str, dict[int, tuple[int, str]]]:
    """Blank comments, strings, and char literals preserving newlines and string offsets."""
    masked, string_spans, _ = _lex_rust_full(text)
    return masked, string_spans


def _find_matching_delim(text: str, open_idx: int, open_ch: str, close_ch: str) -> int:
    depth = 0
    n = len(text)
    idx = open_idx
    while idx < n:
        ch = text[idx]
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return idx + 1
        idx += 1
    return n


def _split_cfg_args(expr: str) -> list[str]:
    args: list[str] = []
    depth = 0
    start = 0
    for idx, ch in enumerate(expr):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            part = expr[start:idx].strip()
            if part:
                args.append(part)
            start = idx + 1
    tail = expr[start:].strip()
    if tail:
        args.append(tail)
    return args


_CFG_CALL_RE = re.compile(r"^(?P<op>cfg|not|all|any)\s*\((?P<inner>.*)\)$", re.DOTALL)
_TEST_PATH_IDENT_RE = re.compile(r"^(?:[A-Za-z0-9_]+\s*::\s*)*test$")


def _eval_cfg_predicate(pred: str, *, test_enabled: bool = False) -> bool | None:
    """Evaluate a `#[cfg(...)]` boolean predicate in Kleene 3-valued logic."""
    s = pred.strip()
    if s == "true":
        return True
    if s == "false":
        return False
    if s == "test":
        return test_enabled
    m = _CFG_CALL_RE.match(s)
    if m is None:
        return None
    op = m.group("op")
    inner = m.group("inner")
    if op == "not":
        args = _split_cfg_args(inner)
        if len(args) != 1:
            return None
        sub = _eval_cfg_predicate(args[0], test_enabled=test_enabled)
        return None if sub is None else (not sub)
    if op == "all":
        args = _split_cfg_args(inner)
        if not args:
            return True
        vals = [_eval_cfg_predicate(arg, test_enabled=test_enabled) for arg in args]
        if any(v is False for v in vals):
            return False
        if all(v is True for v in vals):
            return True
        return None
    if op == "any":
        args = _split_cfg_args(inner)
        if not args:
            return False
        vals = [_eval_cfg_predicate(arg, test_enabled=test_enabled) for arg in args]
        if any(v is True for v in vals):
            return True
        if all(v is False for v in vals):
            return False
        return None
    return None


def _is_test_attribute(attr_text: str, *, allow_inner: bool = False) -> bool:
    inner = attr_text.strip()
    if inner.startswith("#"):
        inner = inner[1:].strip()
    is_inner = False
    if inner.startswith("!"):
        if not allow_inner:
            return False
        is_inner = True
        inner = inner[1:].strip()
    if inner.startswith("[") and inner.endswith("]"):
        inner = inner[1:-1].strip()
    if not is_inner and _TEST_PATH_IDENT_RE.match(inner):
        return True
    m = _CFG_CALL_RE.match(inner)
    if m is not None and m.group("op") == "cfg":
        return _eval_cfg_predicate(m.group("inner"), test_enabled=False) is False
    if inner.startswith("cfg_attr"):
        lp = inner.find("(")
        if lp != -1 and inner[:lp].strip() == "cfg_attr" and inner.endswith(")"):
            args = _split_cfg_args(inner[lp + 1 : -1])
            if len(args) >= 2 and _eval_cfg_predicate(args[0], test_enabled=False) is True:
                return any(
                    _is_test_attribute(f"[{arg}]", allow_inner=is_inner)
                    for arg in args[1:]
                )
    return False


def _is_dead_cfg_in_both_modes(attr_text: str) -> bool:
    """Return True if a `#[cfg(...)]` or unconditional `#[cfg_attr(...)]` disables in both prod and test."""
    inner = attr_text.strip()
    if inner.startswith("#"):
        inner = inner[1:].strip()
    if inner.startswith("!"):
        inner = inner[1:].strip()
    if inner.startswith("[") and inner.endswith("]"):
        inner = inner[1:-1].strip()
    m = _CFG_CALL_RE.match(inner)
    if m is not None and m.group("op") == "cfg":
        return (
            _eval_cfg_predicate(m.group("inner"), test_enabled=False) is False
            and _eval_cfg_predicate(m.group("inner"), test_enabled=True) is False
        )
    if inner.startswith("cfg_attr"):
        lp = inner.find("(")
        if lp != -1 and inner[:lp].strip() == "cfg_attr" and inner.endswith(")"):
            args = _split_cfg_args(inner[lp + 1 : -1])
            if (
                len(args) >= 2
                and _eval_cfg_predicate(args[0], test_enabled=False) is True
                and _eval_cfg_predicate(args[0], test_enabled=True) is True
            ):
                return any(_is_dead_cfg_in_both_modes(f"[{arg}]") for arg in args[1:])
    return False


_SEMICOLON_HEAD_TOKEN_RE = re.compile(r"r#[A-Za-z_][A-Za-z0-9_]*|[A-Za-z_][A-Za-z0-9_]*|;|\{")


def _item_expects_semicolon(lex_masked: str, item_start: int) -> bool:
    n = len(lex_masked)
    pos = item_start
    while pos < n and lex_masked[pos].isspace():
        pos += 1
    if lex_masked.startswith("pub", pos):
        k = pos + 3
        while k < n and lex_masked[k].isspace():
            k += 1
        if k < n and lex_masked[k] == "(":
            pos = _find_matching_delim(lex_masked, k, "(", ")")
            while pos < n and lex_masked[pos].isspace():
                pos += 1
        elif k > pos + 3:
            pos = k
    tokens: list[str] = []
    for tok_m in _SEMICOLON_HEAD_TOKEN_RE.finditer(lex_masked, pos):
        tok = tok_m.group(0)
        if tok in {";", "{"}:
            break
        tokens.append(tok)
        if len(tokens) >= 6:
            break
    if not tokens:
        return False
    idx = 1 if tokens[0] == "default" and len(tokens) > 1 else 0
    head = tokens[idx]
    if head in {"use", "static"}:
        return True
    if head == "const":
        nxt = tokens[idx + 1] if idx + 1 < len(tokens) else ""
        return nxt not in {"fn", "unsafe", "extern", "trait"}
    return False


def _scan_rust_item_end(lex_masked: str, item_start: int, limit: int | None = None) -> int:
    n = len(lex_masked) if limit is None else min(limit, len(lex_masked))
    expect_semicolon = _item_expects_semicolon(lex_masked, item_start)
    cur = item_start
    while cur < n:
        ch = lex_masked[cur]
        if ch == "(":
            cur = _find_matching_delim(lex_masked, cur, "(", ")")
            continue
        if ch == "[":
            cur = _find_matching_delim(lex_masked, cur, "[", "]")
            continue
        if ch == ";":
            return cur + 1
        if ch == "{":
            block_end = _find_matching_delim(lex_masked, cur, "{", "}")
            if expect_semicolon:
                cur = block_end
                continue
            k = block_end
            while k < n and lex_masked[k].isspace():
                k += 1
            if k < n and (lex_masked[k] in {",", ">"} or lex_masked.startswith("::", k)):
                cur = block_end
                continue
            return block_end
        cur += 1
    return n


def _mask_cfg_test_items(lex_masked: str) -> str:
    """Blank inline `#[cfg(test)]` / `#![cfg(test)]` / `#[test]` items without eating external `mod tests;`."""
    if "#" not in lex_masked:
        return lex_masked

    n = len(lex_masked)
    chunks: list[str] = []
    copied = 0
    pos = 0
    scan_idx = 0
    brace_stack: list[int] = []
    while pos < n:
        match = _CFG_OR_TEST_START_RE.search(lex_masked, pos)
        if match is None:
            break
        attr_start = match.start()
        for idx in range(scan_idx, attr_start):
            ch = lex_masked[idx]
            if ch == "{":
                brace_stack.append(idx)
            elif ch == "}" and brace_stack:
                brace_stack.pop()
        scan_idx = attr_start

        lbrack = lex_masked.find("[", attr_start)
        if lbrack == -1:
            break
        attr_end = _find_matching_delim(lex_masked, lbrack, "[", "]")
        attr_body = lex_masked[attr_start:attr_end]
        is_inner = match.group("bang") == "!"
        if not _is_test_attribute(attr_body, allow_inner=is_inner):
            pos = attr_end
            continue

        if is_inner:
            if brace_stack:
                item_end = max(attr_end, _find_matching_delim(lex_masked, brace_stack[-1], "{", "}") - 1)
            else:
                item_end = n
        else:
            cur = attr_end
            while cur < n:
                while cur < n and lex_masked[cur].isspace():
                    cur += 1
                if cur < n and lex_masked[cur] == "#":
                    nxt_lbrack = lex_masked.find("[", cur)
                    if nxt_lbrack != -1 and lex_masked[cur + 1 : nxt_lbrack].strip() in {"", "!"}:
                        cur = _find_matching_delim(lex_masked, nxt_lbrack, "[", "]")
                        continue
                break
            item_end = _scan_rust_item_end(lex_masked, cur, n)

        if attr_start > copied:
            chunks.append(lex_masked[copied:attr_start])
        chunks.append(_blank_preserving_newlines(lex_masked[attr_start:item_end]))
        copied = item_end
        pos = item_end
        scan_idx = item_end

    if copied == 0:
        return lex_masked
    if copied < n:
        chunks.append(lex_masked[copied:])
    return "".join(chunks)


def _strip_rust_attributes(text: str) -> str:
    if "#" not in text:
        return text
    n = len(text)
    chunks: list[str] = []
    copied = 0
    pos = 0
    while pos < n:
        match = _ATTR_START_RE.search(text, pos)
        if match is None:
            break
        start = match.start()
        lbrack = text.find("[", start)
        end = _find_matching_delim(text, lbrack, "[", "]")
        if start > copied:
            chunks.append(text[copied:start])
        chunks.append(_blank_preserving_newlines(text[start:end]))
        copied = end
        pos = end
    if copied == 0:
        return text
    if copied < n:
        chunks.append(text[copied:])
    return "".join(chunks)


def mask_rust_source(
    text: str,
    *,
    strip_cfg_test: bool = False,
    strip_attributes: bool = True,
) -> str:
    """Mask comments, string/char literals, optional `#[cfg(test)]` blocks, and attributes."""
    masked, _ = _lex_rust_with_spans(text)
    if strip_cfg_test:
        masked = _mask_cfg_test_items(masked)
    if strip_attributes:
        masked = _strip_rust_attributes(masked)
    return masked


def _build_package_dir_map(rust_root: Path) -> dict[Path, str]:
    pkg_map: dict[Path, str] = {}
    for mf_path in collect_cargo_manifests(rust_root, require_nonempty=False):
        if mf_path.parent == rust_root:
            continue
        with contextlib.suppress(ValueError, tomllib.TOMLDecodeError):
            data = load_toml_strict(mf_path)
            pkg = data.get("package")
            if isinstance(pkg, dict) and isinstance(pkg.get("name"), str):
                pkg_map[mf_path.parent.resolve()] = mf_path.parent.relative_to(rust_root).as_posix()
    return pkg_map


def _owning_crate_dir(path: Path, rust_root: Path, pkg_map: Mapping[Path, str]) -> str | None:
    resolved = path.resolve()
    rust_resolved = rust_root.resolve()
    try:
        resolved.relative_to(rust_resolved)
    except ValueError:
        return None
    start = resolved if resolved.is_dir() else resolved.parent
    for cand in (start, *start.parents):
        if cand in pkg_map:
            return pkg_map[cand]
        if cand == rust_resolved:
            break
    return None


def _line_of_offset(newline_offsets: Sequence[int], offset: int) -> int:
    return bisect.bisect_right(newline_offsets, offset) + 1


def _newline_offsets(text: str) -> list[int]:
    return [idx for idx, ch in enumerate(text) if ch == "\n"]


def _find_next_arg_pos(
    masked: str,
    string_spans: Mapping[int, tuple[int, str]],
    pos: int,
    char_spans: Mapping[int, tuple[int, str]] | None = None,
) -> int:
    n = len(masked)
    while (
        pos < n
        and pos not in string_spans
        and (char_spans is None or pos not in char_spans)
        and masked[pos].isspace()
    ):
        pos += 1
    return pos


_LEADING_ENV_RE = re.compile(
    r"(?:::)?(?:[A-Za-z_][A-Za-z0-9_]*(?:\s*::\s*[A-Za-z_][A-Za-z0-9_]*)*\s*::\s*)?"
    r"(?:option_)?env\s*!\s*(?P<delim>[\(\[\{])"
)
_LEADING_CONCAT_RE = re.compile(
    r"(?:::)?(?:[A-Za-z_][A-Za-z0-9_]*(?:\s*::\s*[A-Za-z_][A-Za-z0-9_]*)*\s*::\s*)?"
    r"concat\s*!\s*(?P<delim>[\(\[\{])"
)
_MACRO_CLOSE_DELIMS: dict[str, str] = {"(": ")", "[": "]", "{": "}"}


def _first_top_level_comma(text: str, start: int, end: int) -> int | None:
    depth = 0
    idx = start
    while idx < end:
        ch = text[idx]
        if ch in {"(", "["}:
            depth += 1
        elif ch in {")", "]"}:
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            return idx
        idx += 1
    return None


_NESTED_CFG_ATTR_HEAD_RE = re.compile(r"cfg_attr\s*\(")
_CFG_ATTR_PATH_EQ_RE = re.compile(r"path\s*=")


def _scan_cfg_attr_body(
    masked: str,
    string_spans: Mapping[int, tuple[int, str]],
    args_start: int,
    args_end: int,
    conds: Sequence[str],
    targets: list[tuple[int, bool, str]],
) -> None:
    segs = _split_top_level_concat_args(masked, args_start, args_end)
    if any(_is_dead_cfg_in_both_modes(f"[{masked[s:e]}]") for s, e in segs):
        return
    for seg_start, seg_end in segs:
        cur = _find_next_arg_pos(masked, string_spans, seg_start)
        if cur >= seg_end:
            continue

        nested_m = _NESTED_CFG_ATTR_HEAD_RE.match(masked, cur)
        if nested_m is not None and nested_m.end() <= seg_end:
            sub_lparen = nested_m.end() - 1
            sub_rparen = min(seg_end, _find_matching_delim(masked, sub_lparen, "(", ")"))
            if not masked[sub_rparen:seg_end].strip() and not any(
                sub_rparen <= sp < seg_end for sp in string_spans
            ):
                sub_comma = _first_top_level_comma(masked, sub_lparen + 1, sub_rparen - 1)
                if sub_comma is not None:
                    sub_cond = masked[sub_lparen + 1 : sub_comma].strip()
                    _scan_cfg_attr_body(
                        masked,
                        string_spans,
                        sub_comma + 1,
                        sub_rparen - 1,
                        (*conds, sub_cond),
                        targets,
                    )
                    continue

        path_m = _CFG_ATTR_PATH_EQ_RE.match(masked, cur)
        if path_m is not None and path_m.end() <= seg_end:
            arg_pos = _find_next_arg_pos(masked, string_spans, path_m.end())
            span = string_spans.get(arg_pos)
            if (
                span is not None
                and span[0] <= seg_end
                and not masked[span[0] : seg_end].strip()
                and not any(span[0] <= sp < seg_end for sp in string_spans)
            ):
                active_in_prod = all(
                    _eval_cfg_predicate(c, test_enabled=False) is not False for c in conds
                )
                active_in_test = all(
                    _eval_cfg_predicate(c, test_enabled=True) is not False for c in conds
                )
                if not active_in_prod and not active_in_test:
                    continue
                only_in_test = (not active_in_prod) and active_in_test
                targets.append((path_m.start(), only_in_test, span[1]))


def _extract_attr_path_targets(
    masked: str,
    string_spans: Mapping[int, tuple[int, str]],
    start: int,
    end: int,
) -> list[tuple[int, bool, str]]:
    """Extract `(offset, only_in_test, path_str)` targets from `#[path]` and `#[cfg_attr(..., path = ...)]`."""
    targets: list[tuple[int, bool, str]] = []
    for m in _PATH_ATTR_RE.finditer(masked, start, end):
        arg_pos = _find_next_arg_pos(masked, string_spans, m.end())
        span = string_spans.get(arg_pos)
        if span is not None and arg_pos < end:
            targets.append((m.start(), False, span[1]))

    for m in _CFG_ATTR_START_RE.finditer(masked, start, end):
        lparen = masked.find("(", m.start(), end)
        if lparen == -1:
            continue
        rparen = min(end, _find_matching_delim(masked, lparen, "(", ")"))
        comma = _first_top_level_comma(masked, lparen + 1, rparen - 1)
        if comma is None:
            continue
        cond = masked[lparen + 1 : comma].strip()
        _scan_cfg_attr_body(masked, string_spans, comma + 1, rparen - 1, (cond,), targets)

    targets.sort(key=lambda item: item[0])
    return targets


def _extract_path_attr_targets(
    masked: str,
    string_spans: Mapping[int, tuple[int, str]],
) -> list[tuple[int, str]]:
    targets: list[tuple[int, bool, str]] = []

    def _walk_range(start: int, end: int, block_dead: bool) -> None:
        if block_dead:
            return
        pos = start
        while pos < end:
            while pos < end and masked[pos].isspace():
                pos += 1
            if pos >= end:
                break
            item_dead = False
            outer_attrs: list[tuple[int, int]] = []
            while pos < end and masked[pos] == "#":
                k = pos + 1
                while k < end and masked[k].isspace():
                    k += 1
                is_inner = k < end and masked[k] == "!"
                lbrack = masked.find("[", pos, end)
                if lbrack == -1:
                    pos = end
                    break
                attr_end = min(end, _find_matching_delim(masked, lbrack, "[", "]"))
                attr_body = masked[pos:attr_end]
                if is_inner:
                    if _is_dead_cfg_in_both_modes(attr_body):
                        block_dead = True
                else:
                    if _is_dead_cfg_in_both_modes(attr_body):
                        item_dead = True
                    outer_attrs.append((pos, attr_end))
                pos = attr_end
                while pos < end and masked[pos].isspace():
                    pos += 1
            if block_dead:
                return
            if not item_dead:
                for a_start, a_end in outer_attrs:
                    targets.extend(_extract_attr_path_targets(masked, string_spans, a_start, a_end))
            if pos >= end:
                break
            item_end = _scan_rust_item_end(masked, pos, end)
            if not item_dead:
                cur = pos
                while cur < item_end:
                    if masked[cur] == "{":
                        blk_end = min(item_end, _find_matching_delim(masked, cur, "{", "}"))
                        _walk_range(cur + 1, max(cur + 1, blk_end - 1), False)
                        cur = blk_end
                        continue
                    cur += 1
            pos = item_end

    _walk_range(0, len(masked), False)
    targets.sort(key=lambda item: item[0])
    return [(off, path_str) for off, _, path_str in targets]


def _split_top_level_concat_args(masked: str, start: int, end: int) -> list[tuple[int, int]]:
    segments: list[tuple[int, int]] = []
    depth_paren = 0
    depth_brack = 0
    depth_brace = 0
    seg_start = start
    for idx in range(start, end):
        ch = masked[idx]
        if ch == "(":
            depth_paren += 1
        elif ch == ")":
            depth_paren = max(0, depth_paren - 1)
        elif ch == "[":
            depth_brack += 1
        elif ch == "]":
            depth_brack = max(0, depth_brack - 1)
        elif ch == "{":
            depth_brace += 1
        elif ch == "}":
            depth_brace = max(0, depth_brace - 1)
        elif ch == "," and depth_paren == 0 and depth_brack == 0 and depth_brace == 0:
            segments.append((seg_start, idx))
            seg_start = idx + 1
    if seg_start < end:
        segments.append((seg_start, end))
    return segments


_CONCAT_INT_LIT_RE = re.compile(
    r"^(?P<neg>-)?\s*(?:"
    r"0x(?P<hex>[0-9a-fA-F][0-9a-fA-F_]*)"
    r"|0o(?P<oct>[0-7][0-7_]*)"
    r"|0b(?P<bin>[01][01_]*)"
    r"|(?P<dec>[0-9][0-9_]*)"
    r")(?:_?(?P<suffix>i8|i16|i32|i64|i128|isize|u8|u16|u32|u64|u128|usize))?$"
)
_CONCAT_FLOAT_LIT_RE = re.compile(
    r"^(?P<neg>-)?\s*(?P<num>[0-9][0-9_]*\.[0-9_]*(?:[eE][+-]?[0-9_]+)?|[0-9][0-9_]*[eE][+-]?[0-9_]+)"
    r"(?:_?(?:f32|f64))?$"
)


def _eval_concat_arg(
    masked: str,
    string_spans: Mapping[int, tuple[int, str]],
    seg_start: int,
    seg_end: int,
    char_spans: Mapping[int, tuple[int, str]] | None = None,
) -> tuple[str, bool, bool] | None:
    """Evaluate one `concat!` argument returning `(text, has_manifest_dir, is_exempt)` or `None`."""
    arg_pos = _find_next_arg_pos(masked, string_spans, seg_start, char_spans)
    if arg_pos >= seg_end:
        return "", False, False

    span = string_spans.get(arg_pos)
    if span is not None:
        span_end, span_val = span
        if (
            span_end <= seg_end
            and not masked[span_end:seg_end].strip()
            and not any(span_end <= sp < seg_end for sp in string_spans)
            and (char_spans is None or not any(span_end <= cp < seg_end for cp in char_spans))
        ):
            return span_val, False, False
        return None

    c_span = char_spans.get(arg_pos) if char_spans is not None else None
    if c_span is not None:
        c_end, c_val = c_span
        if (
            c_end <= seg_end
            and not masked[c_end:seg_end].strip()
            and not any(c_end <= sp < seg_end for sp in string_spans)
            and not any(c_end <= cp < seg_end for cp in (char_spans or ()))
        ):
            return c_val, False, False
        return None

    env_m = _LEADING_ENV_RE.match(masked, arg_pos)
    if env_m is not None and env_m.end() <= seg_end:
        env_open = env_m.end() - 1
        env_open_ch = env_m.group("delim")
        env_close = _find_matching_delim(masked, env_open, env_open_ch, _MACRO_CLOSE_DELIMS[env_open_ch])
        if env_close <= seg_end and not masked[env_close:seg_end].strip():
            var_pos = _find_next_arg_pos(masked, string_spans, env_open + 1, char_spans)
            var_span = string_spans.get(var_pos)
            var_name = var_span[1] if var_span is not None and var_pos < env_close else ""
            if var_name == "CARGO_MANIFEST_DIR":
                return "", True, False
            return "", False, True
        return None

    nested_m = _LEADING_CONCAT_RE.match(masked, arg_pos)
    if nested_m is not None and nested_m.end() <= seg_end:
        sub_open = nested_m.end() - 1
        sub_open_ch = nested_m.group("delim")
        sub_close = _find_matching_delim(masked, sub_open, sub_open_ch, _MACRO_CLOSE_DELIMS[sub_open_ch])
        if sub_close <= seg_end and not masked[sub_close:seg_end].strip():
            return _eval_concat_segments(
                masked,
                string_spans,
                sub_open + 1,
                max(sub_open + 1, sub_close - 1),
                char_spans,
            )
        return None

    tok = masked[arg_pos:seg_end].strip()
    if tok in {"true", "false"}:
        return tok, False, False
    int_m = _CONCAT_INT_LIT_RE.match(tok)
    if int_m is not None:
        neg = int_m.group("neg") is not None
        suffix = int_m.group("suffix") or ""
        if neg and suffix.startswith("u"):
            return None
        if int_m.group("hex") is not None:
            val = int(int_m.group("hex").replace("_", ""), 16)
        elif int_m.group("oct") is not None:
            val = int(int_m.group("oct").replace("_", ""), 8)
        elif int_m.group("bin") is not None:
            val = int(int_m.group("bin").replace("_", ""), 2)
        else:
            val = int(int_m.group("dec").replace("_", ""), 10)
        return str(-val if neg else val), False, False
    flt_m = _CONCAT_FLOAT_LIT_RE.match(tok)
    if flt_m is not None:
        neg_s = "-" if flt_m.group("neg") is not None else ""
        num_s = flt_m.group("num").replace("_", "")
        return f"{neg_s}{num_s}", False, False

    return None


def _eval_concat_segments(
    masked: str,
    string_spans: Mapping[int, tuple[int, str]],
    start: int,
    end: int,
    char_spans: Mapping[int, tuple[int, str]] | None = None,
) -> tuple[str, bool, bool] | None:
    parts: list[str] = []
    has_manifest_dir = False
    for seg_start, seg_end in _split_top_level_concat_args(masked, start, end):
        res = _eval_concat_arg(masked, string_spans, seg_start, seg_end, char_spans)
        if res is None:
            return None
        text_part, seg_manifest, seg_exempt = res
        if seg_exempt:
            return "", False, True
        if seg_manifest:
            has_manifest_dir = True
        parts.append(text_part)
    return "".join(parts), has_manifest_dir, False


def _resolve_include_concat(
    masked: str,
    string_spans: Mapping[int, tuple[int, str]],
    concat_match: re.Match[str],
    rs_path: Path,
    rust_root: Path,
    src_crate: str | None,
    char_spans: Mapping[int, tuple[int, str]] | None = None,
) -> tuple[str, Path] | None:
    concat_open = concat_match.end() - 1
    concat_open_ch = concat_match.group("delim")
    concat_close_ch = _MACRO_CLOSE_DELIMS[concat_open_ch]
    inner_close = _find_matching_delim(masked, concat_open, concat_open_ch, concat_close_ch)
    eval_res = _eval_concat_segments(
        masked,
        string_spans,
        concat_open + 1,
        max(concat_open + 1, inner_close - 1),
        char_spans,
    )
    if eval_res is None:
        return None
    raw_joined, has_manifest_dir, is_exempt = eval_res
    if is_exempt:
        return None
    if has_manifest_dir:
        joined = raw_joined.lstrip("/")
        if not joined:
            return None
        base_dir = (rust_root / src_crate) if src_crate is not None else rust_root
        return joined, (base_dir / joined).resolve()

    if not raw_joined:
        return None
    return raw_joined, (rs_path.parent / raw_joined).resolve()


def find_path_and_include_escapes(
    rust_root: Path,
    *,
    include_data_macros: bool = False,
) -> list[RustScannerHit]:
    """Detect `#[path = "..."]`, `#[cfg_attr(..., path = "...")]`, and `include!(...)` escapes."""
    rust_resolved = rust_root.resolve()
    pkg_map = _build_package_dir_map(rust_root)
    hits: list[RustScannerHit] = []

    for rs_path in collect_rs_files(rust_root, require_nonempty=False):
        text = _read_utf8_no_bom(rs_path)
        if "path" not in text and "include" not in text:
            continue
        rel_file = rs_path.relative_to(rust_root).as_posix()
        masked, string_spans, char_spans = _lex_rust_full(text)
        nl_offsets = _newline_offsets(text)
        src_crate = _owning_crate_dir(rs_path, rust_root, pkg_map)

        for attr_off, target_str in _extract_path_attr_targets(masked, string_spans):
            line_no = _line_of_offset(nl_offsets, attr_off)
            resolved = (rs_path.parent / target_str).resolve()
            dst_crate = _owning_crate_dir(resolved, rust_root, pkg_map)

            if not resolved.is_relative_to(rust_resolved):
                hits.append(
                    RustScannerHit(
                        "path_escape_out_of_tree",
                        rel_file,
                        line_no,
                        target_str,
                        f"#[path] escapes code/rust/: {target_str}",
                    )
                )
            elif not resolved.exists():
                hits.append(
                    RustScannerHit(
                        "path_escape_missing_target",
                        rel_file,
                        line_no,
                        target_str,
                        f"#[path] target does not exist: {target_str}",
                    )
                )
            elif src_crate is None or dst_crate is None or src_crate != dst_crate:
                hits.append(
                    RustScannerHit(
                        "path_escape",
                        rel_file,
                        line_no,
                        target_str,
                        f"#[path] crosses crate boundary ({src_crate!r} -> {dst_crate!r}): {target_str}",
                    )
                )

        for m in _INCLUDE_MACRO_RE.finditer(masked):
            macro_name = m.group("macro")
            if macro_name != "include" and not include_data_macros:
                continue
            outer_open = m.end() - 1
            outer_open_ch = m.group("delim")
            outer_close = _find_matching_delim(
                masked, outer_open, outer_open_ch, _MACRO_CLOSE_DELIMS[outer_open_ch]
            )
            arg_pos = _find_next_arg_pos(masked, string_spans, m.end())
            if arg_pos >= outer_close:
                continue
            if _LEADING_ENV_RE.match(masked, arg_pos) is not None:
                continue
            concat_m = _LEADING_CONCAT_RE.match(masked, arg_pos)
            if concat_m is not None:
                concat_res = _resolve_include_concat(
                    masked, string_spans, concat_m, rs_path, rust_root, src_crate, char_spans
                )
                if concat_res is None:
                    continue
                target_str, resolved = concat_res
            else:
                span = string_spans.get(arg_pos)
                if span is None:
                    continue
                target_str = span[1]
                resolved = (rs_path.parent / target_str).resolve()

            line_no = _line_of_offset(nl_offsets, m.start())
            dst_crate = _owning_crate_dir(resolved, rust_root, pkg_map)
            if not resolved.is_relative_to(rust_resolved):
                hits.append(
                    RustScannerHit(
                        "include_escape_out_of_tree",
                        rel_file,
                        line_no,
                        target_str,
                        f"{macro_name}! escapes code/rust/: {target_str}",
                    )
                )
            elif not resolved.exists():
                hits.append(
                    RustScannerHit(
                        "include_escape_missing_target",
                        rel_file,
                        line_no,
                        target_str,
                        f"{macro_name}! target missing: {target_str}",
                    )
                )
            elif src_crate is None or dst_crate is None or src_crate != dst_crate:
                hits.append(
                    RustScannerHit(
                        "include_escape",
                        rel_file,
                        line_no,
                        target_str,
                        f"{macro_name}! crosses crate boundary ({src_crate!r} -> {dst_crate!r}): {target_str}",
                    )
                )

    return hits


def find_out_of_tree_targets(rust_root: Path) -> list[RustScannerHit]:
    """Inspect Cargo manifest target paths (`[lib]`, `[[bin]]`, `[[test]]`, etc.) for escapes."""
    rust_resolved = rust_root.resolve()
    hits: list[RustScannerHit] = []

    for mf_path in collect_cargo_manifests(rust_root, require_nonempty=False):
        mf_rel = mf_path.relative_to(rust_root).as_posix()
        data = load_toml_strict(mf_path)
        crate_dir = mf_path.parent.resolve()
        candidates: list[tuple[str, str]] = []

        pkg = data.get("package", {})
        if isinstance(pkg, dict):
            build_val = pkg.get("build")
            if isinstance(build_val, str):
                candidates.append(("package.build", build_val))

        lib_tbl = data.get("lib")
        if isinstance(lib_tbl, dict) and isinstance(lib_tbl.get("path"), str):
            candidates.append(("lib", lib_tbl["path"]))

        for section in ("bin", "test", "bench", "example"):
            entries = data.get(section)
            if isinstance(entries, list):
                for entry in entries:
                    if isinstance(entry, dict) and isinstance(entry.get("path"), str):
                        name = str(entry.get("name", section))
                        candidates.append((f"{section}:{name}", entry["path"]))

        for target_label, target_rel in candidates:
            resolved = (crate_dir / target_rel).resolve()
            if not resolved.is_relative_to(rust_resolved):
                hits.append(
                    RustScannerHit(
                        "out_of_rust_tree_target",
                        mf_rel,
                        1,
                        f"{target_label}={target_rel}",
                        f"Cargo target leaves code/rust/: {target_rel}",
                    )
                )
            elif not resolved.is_relative_to(crate_dir):
                hits.append(
                    RustScannerHit(
                        "out_of_crate_target",
                        mf_rel,
                        1,
                        f"{target_label}={target_rel}",
                        f"Cargo target leaves crate dir {mf_path.parent.name}: {target_rel}",
                    )
                )
            elif not resolved.exists():
                hits.append(
                    RustScannerHit(
                        "missing_cargo_target",
                        mf_rel,
                        1,
                        f"{target_label}={target_rel}",
                        f"Cargo target path missing on disk: {target_rel}",
                    )
                )
    return hits


def find_orphan_manifests_and_lockfiles(
    rust_root: Path,
    *,
    allowed_standalone_manifests: Sequence[str] = ALLOWED_STANDALONE_MANIFESTS,
) -> list[RustScannerHit]:
    """Detect non-workspace manifests, `*.Cargo.toml`, and redundant `Cargo.lock` files."""
    ws = parse_workspace_cargo(rust_root)
    allowed_manifests = {"Cargo.toml", *ws.manifest_to_crate.keys(), *allowed_standalone_manifests}
    allowed_locks = {"Cargo.lock"}
    for standalone_mf in allowed_standalone_manifests:
        parent = Path(standalone_mf).parent.as_posix()
        lock_rel = "Cargo.lock" if parent in {"", "."} else f"{parent}/Cargo.lock"
        allowed_locks.add(lock_rel)

    tomls, locks = collect_all_toml_and_lock_files(rust_root)
    hits: list[RustScannerHit] = []
    for path in tomls:
        rel = path.relative_to(rust_root).as_posix()
        name = path.name
        is_cargo_manifest = (
            name == "Cargo.toml"
            or name.endswith(".Cargo.toml")
            or name.startswith("Cargo.toml.")
        )
        if not is_cargo_manifest:
            continue
        if rel not in allowed_manifests:
            hits.append(
                RustScannerHit(
                    "orphan_manifest",
                    rel,
                    1,
                    name,
                    f"Manifest outside workspace members and allowed standalone set: {rel}",
                )
            )
    for path in locks:
        rel = path.relative_to(rust_root).as_posix()
        if rel not in allowed_locks:
            hits.append(
                RustScannerHit(
                    "redundant_lockfile",
                    rel,
                    1,
                    path.name,
                    f"Redundant lockfile outside workspace/allowed standalone root: {rel}",
                )
            )
    return hits


def _collect_cargo_target_sets(
    rs_files: Sequence[Path],
    rust_root: Path | None = None,
) -> tuple[set[Path], set[Path], set[Path], set[Path], dict[Path, Path]]:
    """Collect explicit Cargo targets, special subdirs, and crate owning dirs."""
    manifest_paths: set[Path] = set()
    if rust_root is not None:
        manifest_paths.update(collect_cargo_manifests(rust_root, require_nonempty=False))
    else:
        seen_dirs: set[Path] = set()
        for rs_path in rs_files:
            for cand_dir in (rs_path.parent, *rs_path.parent.parents):
                if cand_dir in seen_dirs:
                    break
                seen_dirs.add(cand_dir)
                mf = cand_dir / "Cargo.toml"
                if mf.is_file():
                    manifest_paths.add(mf)

    all_target_files: set[Path] = set()
    lib_bin_targets: set[Path] = set()
    test_only_targets: set[Path] = set()
    special_dirs: set[Path] = set()
    crate_dirs: set[Path] = set()

    for mf_path in sorted(manifest_paths):
        try:
            data = load_toml_strict(mf_path)
        except (OSError, ValueError, tomllib.TOMLDecodeError):
            continue
        if "package" not in data:
            continue
        mf_dir = mf_path.parent.resolve()
        crate_dirs.add(mf_dir)
        lib_tbl = data.get("lib")
        if isinstance(lib_tbl, dict) and isinstance(lib_tbl.get("path"), str):
            p = (mf_dir / lib_tbl["path"]).resolve()
            all_target_files.add(p)
            lib_bin_targets.add(p)
        bins = data.get("bin", [])
        if isinstance(bins, list):
            for ent in bins:
                if isinstance(ent, dict) and isinstance(ent.get("path"), str):
                    p = (mf_dir / ent["path"]).resolve()
                    all_target_files.add(p)
                    lib_bin_targets.add(p)
        for sec in ("test", "bench", "example"):
            entries = data.get(sec, [])
            if isinstance(entries, list):
                for ent in entries:
                    if isinstance(ent, dict) and isinstance(ent.get("path"), str):
                        p = (mf_dir / ent["path"]).resolve()
                        all_target_files.add(p)
                        if p not in lib_bin_targets:
                            test_only_targets.add(p)
        for sub in ("bin", "tests", "examples", "benches"):
            sub_dir = (mf_dir / sub).resolve()
            if sub_dir.is_dir():
                special_dirs.add(sub_dir)
            src_sub = (mf_dir / "src" / sub).resolve()
            if src_sub.is_dir():
                special_dirs.add(src_sub)

    owning_crate: dict[Path, Path] = {}
    for rs_path in rs_files:
        res = rs_path.resolve()
        for cand in (res.parent, *res.parent.parents):
            if cand in crate_dirs:
                owning_crate[res] = cand
                break

    return all_target_files, lib_bin_targets, test_only_targets, special_dirs, owning_crate


def _initial_mod_scope_dir(
    rs_path: Path,
    *,
    crate_target_files: set[Path] | None = None,
    crate_special_dirs: set[Path] | None = None,
) -> Path:
    res = rs_path.resolve()
    if rs_path.name in {"lib.rs", "main.rs", "mod.rs"} or rs_path.name.endswith("_lib.rs"):
        return res.parent
    if crate_target_files is not None and crate_special_dirs is not None:
        if res in crate_target_files or res.parent in crate_special_dirs:
            return res.parent
        return (res.parent / rs_path.stem).resolve()

    owning_mf: Path | None = None
    for cand_dir in (res.parent, *res.parent.parents):
        mf = cand_dir / "Cargo.toml"
        if mf.is_file():
            try:
                data = load_toml_strict(mf)
            except (OSError, ValueError, tomllib.TOMLDecodeError):
                break
            if "package" in data:
                owning_mf = mf
                break
            if "workspace" in data:
                break
    if owning_mf is not None:
        mf_dir = owning_mf.parent.resolve()
        if res.parent in {
            mf_dir / "bin",
            mf_dir / "tests",
            mf_dir / "examples",
            mf_dir / "benches",
            mf_dir / "src/bin",
            mf_dir / "src/tests",
            mf_dir / "src/examples",
            mf_dir / "src/benches",
        }:
            return res.parent
        try:
            data = load_toml_strict(owning_mf)
        except (OSError, ValueError, tomllib.TOMLDecodeError):
            data = {}
        lib_tbl = data.get("lib")
        if (
            isinstance(lib_tbl, dict)
            and isinstance(lib_tbl.get("path"), str)
            and (mf_dir / lib_tbl["path"]).resolve() == res
        ):
            return res.parent
        for sec in ("bin", "test", "bench", "example"):
            entries = data.get(sec, [])
            if isinstance(entries, list):
                for ent in entries:
                    if (
                        isinstance(ent, dict)
                        and isinstance(ent.get("path"), str)
                        and (mf_dir / ent["path"]).resolve() == res
                    ):
                        return res.parent
    elif rs_path.parent.name in {"bin", "tests", "examples", "benches"}:
        return res.parent
    return (res.parent / rs_path.stem).resolve()


def _scan_mod_block(
    lex_masked: str,
    string_spans: Mapping[int, tuple[int, str]],
    start: int,
    end: int,
    scope_dir: Path,
    in_cfg_test: bool,
    cfg_edges: list[tuple[Path, Path]],
    uncond_edges: list[tuple[Path, Path]],
    *,
    path_base_dir: Path | None = None,
    is_file_root: bool = False,
) -> bool:
    eff_path_base = scope_dir if path_base_dir is None else path_base_dir
    block_in_cfg_test = in_cfg_test
    file_has_inner_cfg_test = False
    pos = start
    while pos < end:
        while pos < end and lex_masked[pos].isspace():
            pos += 1
        if pos >= end:
            break

        item_is_test = False
        explicit_paths: list[tuple[bool, str]] = []
        while pos < end and lex_masked[pos] == "#":
            k = pos + 1
            while k < end and lex_masked[k].isspace():
                k += 1
            is_inner = k < end and lex_masked[k] == "!"
            lbrack = lex_masked.find("[", pos, end)
            if lbrack == -1:
                break
            attr_end = min(end, _find_matching_delim(lex_masked, lbrack, "[", "]"))
            attr_body = lex_masked[pos:attr_end]
            if is_inner:
                if _is_test_attribute(attr_body, allow_inner=True):
                    block_in_cfg_test = True
                    if is_file_root:
                        file_has_inner_cfg_test = True
            else:
                if _is_test_attribute(attr_body, allow_inner=False):
                    item_is_test = True
                for _, only_in_test, p_str in _extract_attr_path_targets(
                    lex_masked, string_spans, pos, attr_end
                ):
                    explicit_paths.append((only_in_test, p_str))
            pos = attr_end
            while pos < end and lex_masked[pos].isspace():
                pos += 1

        if pos >= end:
            break

        mod_m = _MOD_DECL_OR_INLINE_RE.match(lex_masked, pos, end)
        if mod_m is not None:
            mod_name = mod_m.group("name")
            delim = mod_m.group("delim")
            eff_test = block_in_cfg_test or item_is_test
            uncond_explicit = [p for only_t, p in explicit_paths if not only_t]
            test_only_explicit = [p for only_t, p in explicit_paths if only_t]
            if delim == ";":
                if uncond_explicit:
                    exp_p = uncond_explicit[-1]
                    target = (eff_path_base / exp_p).resolve()
                    if not target.exists() and scope_dir != eff_path_base:
                        alt = (scope_dir / exp_p).resolve()
                        if alt.exists():
                            target = alt
                    dest = cfg_edges if eff_test else uncond_edges
                    dest.append((target, target.parent))
                else:
                    normal_targets = [
                        ((scope_dir / f"{mod_name}.rs").resolve(), (scope_dir / mod_name).resolve()),
                        ((scope_dir / mod_name / "mod.rs").resolve(), (scope_dir / mod_name).resolve()),
                    ]
                    dest = cfg_edges if eff_test else uncond_edges
                    dest.extend(normal_targets)
                for exp_p in test_only_explicit:
                    target = (eff_path_base / exp_p).resolve()
                    if not target.exists() and scope_dir != eff_path_base:
                        alt = (scope_dir / exp_p).resolve()
                        if alt.exists():
                            target = alt
                    cfg_edges.append((target, target.parent))
                pos = mod_m.end()
                continue

            block_start = mod_m.end() - 1
            block_end = min(end, _find_matching_delim(lex_masked, block_start, "{", "}"))
            child_scope = (
                (eff_path_base / uncond_explicit[-1]).resolve()
                if uncond_explicit
                else (scope_dir / mod_name).resolve()
            )
            _scan_mod_block(
                lex_masked,
                string_spans,
                block_start + 1,
                block_end - 1,
                child_scope,
                eff_test,
                cfg_edges,
                uncond_edges,
                path_base_dir=child_scope,
                is_file_root=False,
            )
            pos = block_end
            continue

        pos = _scan_rust_item_end(lex_masked, pos, end)

    return file_has_inner_cfg_test


def _is_non_prod_integration_target(
    res_path: Path,
    lib_bin_targets: set[Path],
    test_only_targets: set[Path],
    owning_crate: Mapping[Path, Path],
) -> bool:
    if res_path in lib_bin_targets:
        return False
    if res_path in test_only_targets:
        return True
    crate_dir = owning_crate.get(res_path)
    if crate_dir is not None:
        try:
            rel_parts = res_path.relative_to(crate_dir).parts
        except ValueError:
            rel_parts = ()
        if rel_parts and rel_parts[0] in {"tests", "examples", "benches"}:
            return True
        return bool(
            len(rel_parts) >= 2
            and rel_parts[0] == "src"
            and rel_parts[1] in {"tests", "examples", "benches"}
        )
    return res_path.parent.name in {"tests", "examples", "benches"}


def _collect_cfg_test_only_files(
    rs_files: Sequence[Path],
    raw_cache: Mapping[Path, str],
    lexed_cache: dict[Path, tuple[str, dict[int, tuple[int, str]]]],
    *,
    rust_root: Path | None = None,
) -> set[Path]:
    """Identify out-of-line `.rs` files reachable solely via `#[cfg(test)]` / `#![cfg(test)]`."""
    if not rs_files:
        return set()

    resolved_files: dict[Path, Path] = {p.resolve(): p for p in rs_files}
    (
        all_target_files,
        lib_bin_targets,
        test_only_targets,
        special_dirs,
        owning_crate,
    ) = _collect_cargo_target_sets(rs_files, rust_root=rust_root)

    def _get_lexed(rs_path: Path) -> tuple[str, dict[int, tuple[int, str]]]:
        entry = lexed_cache.get(rs_path)
        if entry is None:
            entry = _lex_rust_with_spans(raw_cache[rs_path])
            lexed_cache[rs_path] = entry
        return entry

    test_edges: dict[Path, set[Path]] = {}
    uncond_edges: dict[Path, set[Path]] = {}
    inner_cfg_test_files: set[Path] = set()
    extra_scope_scans: deque[tuple[Path, Path]] = deque()
    scanned_scopes: set[tuple[Path, Path]] = set()

    def _scan_file_at_scope(rs_path: Path, scope_dir: Path) -> None:
        pr = rs_path.resolve()
        if (pr, scope_dir) in scanned_scopes:
            return
        scanned_scopes.add((pr, scope_dir))
        text = raw_cache[rs_path]
        if "mod" not in text and not ("!" in text and "cfg" in text):
            return
        lex_masked, string_spans = _get_lexed(rs_path)
        ce: list[tuple[Path, Path]] = []
        ue: list[tuple[Path, Path]] = []
        has_inner_test = _scan_mod_block(
            lex_masked,
            string_spans,
            0,
            len(lex_masked),
            scope_dir,
            False,
            ce,
            ue,
            path_base_dir=pr.parent,
            is_file_root=True,
        )
        if has_inner_test:
            inner_cfg_test_files.add(pr)
        t_set = test_edges.setdefault(pr, set())
        u_set = uncond_edges.setdefault(pr, set())
        for tgt, child_scope in ce:
            if tgt in resolved_files:
                t_set.add(tgt)
                if (tgt, child_scope) not in scanned_scopes:
                    extra_scope_scans.append((tgt, child_scope))
        for tgt, child_scope in ue:
            if tgt in resolved_files:
                u_set.add(tgt)
                if (tgt, child_scope) not in scanned_scopes:
                    extra_scope_scans.append((tgt, child_scope))

    for rs_path in rs_files:
        init_scope = _initial_mod_scope_dir(
            rs_path,
            crate_target_files=all_target_files,
            crate_special_dirs=special_dirs,
        )
        _scan_file_at_scope(rs_path, init_scope)

    while extra_scope_scans:
        tgt_res, child_scope = extra_scope_scans.popleft()
        orig = resolved_files[tgt_res]
        _scan_file_at_scope(orig, child_scope)

    all_test_targets: set[Path] = set(inner_cfg_test_files)
    for targets in test_edges.values():
        all_test_targets.update(targets)
    if not all_test_targets:
        return set()

    candidate_set: set[Path] = set(all_test_targets)
    cand_queue: deque[Path] = deque(all_test_targets)
    while cand_queue:
        u = cand_queue.popleft()
        for v in test_edges.get(u, set()) | uncond_edges.get(u, set()):
            if v not in candidate_set:
                candidate_set.add(v)
                cand_queue.append(v)

    non_candidates = set(resolved_files) - candidate_set
    prod_roots = {
        p
        for p in non_candidates
        if not _is_non_prod_integration_target(p, lib_bin_targets, test_only_targets, owning_crate)
    }
    prod_reachable: set[Path] = set(prod_roots)
    prod_queue: deque[Path] = deque(prod_roots)
    while prod_queue:
        u = prod_queue.popleft()
        for v in uncond_edges.get(u, set()):
            if v in inner_cfg_test_files:
                continue
            if v not in prod_reachable:
                prod_reachable.add(v)
                prod_queue.append(v)

    return candidate_set - prod_reachable


def _is_owned_by(rel_file: str, owners: Sequence[str]) -> bool:
    for owner in owners:
        if owner.endswith("/"):
            if rel_file.startswith(owner):
                return True
        elif rel_file == owner:
            return True
    return False


def _is_valid_item_prefix(prefix: str, kind: str) -> bool:
    if not prefix:
        return True
    rest = prefix
    pub_m = _LEADING_PUB_VIS_RE.match(rest)
    if pub_m is not None:
        rest = rest[pub_m.end() :].strip()
    if not rest:
        return True
    words = rest.split()
    if kind == "fn":
        return all(w in _ITEM_QUALIFIER_WORDS for w in words)
    return words == ["unsafe"]


def _iter_rust_item_decls(masked: str) -> list[tuple[str, str, int]]:
    """Linear-time item declaration finder immune to regex backtracking."""
    decls: list[tuple[str, str, int]] = []
    for m in _DECL_KEYWORD_RE.finditer(masked):
        kstart = m.start()
        stmt_start = max(
            masked.rfind(";", 0, kstart),
            masked.rfind("{", 0, kstart),
            masked.rfind("}", 0, kstart),
        ) + 1
        prefix = masked[stmt_start:kstart].strip()
        kind = m.group("kind")
        if _is_valid_item_prefix(prefix, kind):
            decls.append((kind, m.group("name"), m.start("name")))
    return decls


_SPACED_TURBOFISH_RE = re.compile(r"::\s*<")
_NESTED_ITEM_RE = re.compile(r"\b(?P<kind>fn|mod|trait|impl|macro_rules)\b")
_MACRO_RULES_HEAD_RE = re.compile(r"\s*!\s*(?:r#)?[A-Za-z_][A-Za-z0-9_]*\s*(?P<delim>[\(\[\{])")
_IF_KW_RE = re.compile(r"\bif\b")
_ELSE_KW_RE = re.compile(r"\s*else\b")


def _find_matching_open_brace(text: str, close_idx: int) -> int:
    depth = 0
    idx = close_idx
    while idx >= 0:
        ch = text[idx]
        if ch == "}":
            depth += 1
        elif ch == "{":
            depth -= 1
            if depth == 0:
                return idx
        idx -= 1
    return -1


def _is_closure_start(body: str, bar_idx: int) -> bool:
    k = bar_idx - 1
    while k >= 0 and body[k].isspace():
        k -= 1
    if k < 0:
        return True
    ch = body[k]
    if ch in {"{", ";", "=", "(", ",", "[", ":", "&", "."}:
        return True
    if ch == "}":
        open_brace = _find_matching_open_brace(body, k)
        if open_brace == -1:
            return False
        inner = body[open_brace + 1 : k].strip()
        return inner == "" or inner.endswith((";", "}"))
    if k >= 1 and body[k - 1 : k + 1] == "=>":
        return True
    if ch.isalnum() or ch == "_":
        word_start = k
        while word_start > 0 and (body[word_start - 1].isalnum() or body[word_start - 1] == "_"):
            word_start -= 1
        if word_start > 0 and body[word_start - 1] == "'":
            return True
        if word_start >= 3 and body[word_start - 3 : word_start] == "'r#":
            return True
        return body[word_start : k + 1] in {"return", "move", "mut", "break", "async"}
    return False


def _ufcs_angle_end(body: str, open_idx: int) -> int | None:
    """If `body[open_idx:]` is `<Type (as Trait)?> :: ...`, return index right after `::`."""
    n = len(body)
    if open_idx >= n or body[open_idx] != "<":
        return None
    angle_depth = 1
    paren_depth = 0
    brack_depth = 0
    idx = open_idx + 1
    while idx < n:
        ch = body[idx]
        if ch == "(":
            paren_depth += 1
        elif ch == ")":
            if paren_depth == 0:
                return None
            paren_depth -= 1
        elif ch == "[":
            brack_depth += 1
        elif ch == "]":
            if brack_depth == 0:
                return None
            brack_depth -= 1
        elif ch == "{":
            if angle_depth == 1 and paren_depth == 0 and brack_depth == 0:
                return None
            idx = _find_matching_delim(body, idx, "{", "}")
            continue
        elif ch == "}":
            return None
        elif ch == ";":
            if brack_depth == 0:
                return None
        elif (
            angle_depth == 1
            and paren_depth == 0
            and brack_depth == 0
            and (ch in {",", "="} or body.startswith("&&", idx) or body.startswith("||", idx))
        ):
            return None
        if ch == "<":
            angle_depth += 1
        elif ch == ">" and (idx == 0 or body[idx - 1] not in {"-", "="}):
            angle_depth -= 1
            if angle_depth == 0:
                after = idx + 1
                while after < n and body[after].isspace():
                    after += 1
                if body.startswith("::", after):
                    return after + 2
                return None
        idx += 1
    return None


def _strip_rust_closures(body: str) -> str:
    """Blank out Rust closure expressions (`|| ...` / `|...| ...`), skipping match-arm `| pat =>`."""
    if "|" not in body:
        return body
    n = len(body)
    out: list[str] = []
    copied = 0
    pos = 0
    while pos < n:
        bar = body.find("|", pos)
        if bar == -1:
            break
        if not _is_closure_start(body, bar):
            pos = bar + 1
            continue
        if bar + 1 < n and body[bar + 1] == "|":
            params_end = bar + 2
        else:
            close_bar = -1
            k = bar + 1
            p_dep = 0
            b_dep = 0
            c_dep = 0
            while k < n:
                ch = body[k]
                if ch == "(":
                    p_dep += 1
                elif ch == ")":
                    if p_dep == 0:
                        break
                    p_dep -= 1
                elif ch == "[":
                    b_dep += 1
                elif ch == "]":
                    if b_dep == 0:
                        break
                    b_dep -= 1
                elif ch == "{":
                    c_dep += 1
                elif ch == "}":
                    if c_dep == 0:
                        break
                    c_dep -= 1
                elif ch == "|" and p_dep == 0 and b_dep == 0 and c_dep == 0:
                    close_bar = k
                    break
                elif p_dep == 0 and b_dep == 0 and c_dep == 0 and (ch == ";" or body.startswith("=>", k)):
                    break
                k += 1
            if close_bar == -1:
                pos = bar + 1
                continue
            params_end = close_bar + 1

        look = params_end
        while look < n and body[look].isspace():
            look += 1
        lp_d = 0
        lb_d = 0
        lc_d = 0
        is_match_arm = False
        if look < n and body[look] != "{" and not body.startswith("->", look):
            while look < n:
                lch = body[look]
                if lch == "(":
                    lp_d += 1
                elif lch == ")":
                    if lp_d == 0:
                        break
                    lp_d -= 1
                elif lch == "[":
                    lb_d += 1
                elif lch == "]":
                    if lb_d == 0:
                        break
                    lb_d -= 1
                elif lch == "{":
                    lc_d += 1
                elif lch == "}":
                    if lc_d == 0:
                        break
                    lc_d -= 1
                elif lp_d == 0 and lb_d == 0 and lc_d == 0:
                    if body.startswith("=>", look):
                        is_match_arm = True
                        break
                    if body.startswith("->", look) or lch in {";", ","}:
                        break
                look += 1
        if is_match_arm:
            pos = bar + 1
            continue

        cur = params_end
        while cur < n and body[cur].isspace():
            cur += 1
        if body.startswith("->", cur):
            cur += 2
            angle_depth = 0
            while cur < n:
                ch = body[cur]
                if ch == "(":
                    cur = _find_matching_delim(body, cur, "(", ")")
                    continue
                if ch == "[":
                    cur = _find_matching_delim(body, cur, "[", "]")
                    continue
                if ch == "<":
                    angle_depth += 1
                elif ch == ">" and (cur == 0 or body[cur - 1] not in {"-", "="}):
                    if angle_depth > 0:
                        angle_depth -= 1
                elif ch == "{" and angle_depth > 0:
                    cur = _find_matching_delim(body, cur, "{", "}")
                    continue
                elif angle_depth == 0 and ch in {"{", ";", ","}:
                    break
                cur += 1

        if cur < n and body[cur] == "{":
            closure_end = _find_matching_delim(body, cur, "{", "}")
        else:
            closure_end = cur
            depth_paren = 0
            depth_brack = 0
            turbofish_angle_depth = 0
            while closure_end < n:
                if turbofish_angle_depth == 0:
                    tf_m = _SPACED_TURBOFISH_RE.match(body, closure_end)
                    if tf_m is not None:
                        turbofish_angle_depth = 1
                        closure_end = tf_m.end()
                        continue
                    if body[closure_end] == "<":
                        ufcs_after = _ufcs_angle_end(body, closure_end)
                        if ufcs_after is not None:
                            closure_end = ufcs_after
                            continue
                ch = body[closure_end]
                if ch == "(":
                    depth_paren += 1
                elif ch == ")":
                    if depth_paren == 0:
                        break
                    depth_paren -= 1
                elif ch == "[":
                    depth_brack += 1
                elif ch == "]":
                    if depth_brack == 0:
                        break
                    depth_brack -= 1
                elif ch == "{":
                    closure_end = _find_matching_delim(body, closure_end, "{", "}")
                    continue
                elif turbofish_angle_depth > 0:
                    if ch == "<":
                        turbofish_angle_depth += 1
                    elif ch == ">" and (closure_end == 0 or body[closure_end - 1] not in {"-", "="}):
                        turbofish_angle_depth -= 1
                elif ch in {"}", ";", ","} and depth_paren == 0 and depth_brack == 0:
                    break
                closure_end += 1

        if bar > copied:
            out.append(body[copied:bar])
        out.append(" " * (closure_end - bar))
        copied = closure_end
        pos = closure_end

    if copied == 0:
        return body
    if copied < n:
        out.append(body[copied:])
    return "".join(out)


def _strip_nested_rust_items(body: str) -> str:
    """Blank out nested `fn` / `mod` / `trait` / `impl` / `macro_rules!` blocks inside a body."""
    n = len(body)
    out: list[str] = []
    copied = 0
    pos = 1
    while pos < n:
        m = _NESTED_ITEM_RE.search(body, pos)
        if m is None:
            break
        kstart = m.start()
        stmt_start = max(
            body.rfind(";", 0, kstart),
            body.rfind("{", 0, kstart),
            body.rfind("}", 0, kstart),
        ) + 1
        prefix = body[stmt_start:kstart].strip()
        kind = m.group("kind")
        if kind == "macro_rules":
            if prefix:
                pos = m.end()
                continue
            mm = _MACRO_RULES_HEAD_RE.match(body, m.end())
            if mm is None:
                pos = m.end()
                continue
            delim = mm.group("delim")
            item_end = _find_matching_delim(body, mm.end() - 1, delim, _MACRO_CLOSE_DELIMS[delim])
            k = item_end
            while k < n and body[k].isspace():
                k += 1
            if k < n and body[k] == ";":
                item_end = k + 1
            if stmt_start > copied:
                out.append(body[copied:stmt_start])
            out.append(_blank_preserving_newlines(body[stmt_start:item_end]))
            copied = item_end
            pos = item_end
            continue
        if kind == "impl":
            rest = prefix
            pub_m = _LEADING_PUB_VIS_RE.match(rest)
            if pub_m is not None:
                rest = rest[pub_m.end() :].strip()
            is_item = rest in {"", "unsafe"}
        else:
            is_item = _is_valid_item_prefix(prefix, kind)
        if not is_item:
            pos = m.end()
            continue
        item_end = _scan_rust_item_end(body, kstart, n)
        if stmt_start > copied:
            out.append(body[copied:stmt_start])
        out.append(_blank_preserving_newlines(body[stmt_start:item_end]))
        copied = item_end
        pos = item_end
    if copied == 0:
        return body
    if copied < n:
        out.append(body[copied:])
    return "".join(out)


_CONST_OR_UNSAFE_BLOCK_HEAD_RE = re.compile(r"^(?:const|unsafe)\b\s*\{")
_LET_KW_PREFIX_RE = re.compile(r"let\b")


def _strip_balanced_outer_parens_and_braces(cond: str) -> str:
    s = cond.strip()
    while len(s) >= 2:
        if s.startswith("(") and s.endswith(")") and _find_matching_delim(s, 0, "(", ")") == len(s):
            s = s[1:-1].strip()
            continue
        if s.startswith("{") and s.endswith("}") and _find_matching_delim(s, 0, "{", "}") == len(s):
            inner = s[1:-1].strip()
            if ";" in inner:
                return ""
            s = inner
            continue
        head_m = _CONST_OR_UNSAFE_BLOCK_HEAD_RE.match(s)
        if head_m is not None:
            brace_idx = head_m.end() - 1
            if _find_matching_delim(s, brace_idx, "{", "}") == len(s):
                inner = s[brace_idx + 1 : -1].strip()
                if ";" in inner:
                    return ""
                s = inner
                continue
        break
    return s


def _split_top_level_bool_op(expr: str, op: str) -> list[str]:
    parts: list[str] = []
    n = len(expr)
    p_dep = 0
    b_dep = 0
    c_dep = 0
    start = 0
    idx = 0
    op_ch = op[0]
    while idx < n:
        ch = expr[idx]
        if ch == "(":
            p_dep += 1
        elif ch == ")":
            p_dep = max(0, p_dep - 1)
        elif ch == "[":
            b_dep += 1
        elif ch == "]":
            b_dep = max(0, b_dep - 1)
        elif ch == "{":
            c_dep += 1
        elif ch == "}":
            c_dep = max(0, c_dep - 1)
        elif (
            p_dep == 0
            and b_dep == 0
            and c_dep == 0
            and expr.startswith(op, idx)
            and (idx == 0 or expr[idx - 1] != op_ch)
            and (idx + 2 >= n or expr[idx + 2] != op_ch)
        ):
            parts.append(expr[start:idx])
            idx += 2
            start = idx
            continue
        idx += 1
    parts.append(expr[start:])
    return parts


def _parse_rust_int_literal(expr: str) -> int | None:
    s = _strip_balanced_outer_parens_and_braces(expr)
    if not s:
        return None
    m = _CONCAT_INT_LIT_RE.match(s)
    if m is None:
        return None
    neg = m.group("neg") is not None
    suffix = m.group("suffix") or ""
    if neg and suffix.startswith("u"):
        return None
    if m.group("hex") is not None:
        val = int(m.group("hex").replace("_", ""), 16)
    elif m.group("oct") is not None:
        val = int(m.group("oct").replace("_", ""), 8)
    elif m.group("bin") is not None:
        val = int(m.group("bin").replace("_", ""), 2)
    else:
        val = int(m.group("dec").replace("_", ""), 10)
    return -val if neg else val


def _eval_const_cmp_cond(s: str) -> bool | None:
    n = len(s)
    p_dep = 0
    b_dep = 0
    c_dep = 0
    found_op: tuple[int, str] | None = None
    idx = 0
    while idx < n:
        ch = s[idx]
        if ch == "(":
            p_dep += 1
        elif ch == ")":
            p_dep = max(0, p_dep - 1)
        elif ch == "[":
            b_dep += 1
        elif ch == "]":
            b_dep = max(0, b_dep - 1)
        elif ch == "{":
            c_dep += 1
        elif ch == "}":
            c_dep = max(0, c_dep - 1)
        elif p_dep == 0 and b_dep == 0 and c_dep == 0:
            op: str | None = None
            if s.startswith(("==", "!=", "<=", ">="), idx):
                op = s[idx : idx + 2]
            elif ch == "<" and not s.startswith("<<", idx):
                op = "<"
            elif ch == ">" and not s.startswith(">>", idx) and (idx == 0 or s[idx - 1] not in {"-", "="}):
                op = ">"
            if op is not None:
                if found_op is not None:
                    return None
                found_op = (idx, op)
                idx += len(op)
                continue
        idx += 1
    if found_op is None:
        return None
    op_idx, op = found_op
    lhs_raw = s[:op_idx]
    rhs_raw = s[op_idx + len(op) :]
    lhs_int = _parse_rust_int_literal(lhs_raw)
    rhs_int = _parse_rust_int_literal(rhs_raw)
    if lhs_int is not None and rhs_int is not None:
        if op == "==":
            return lhs_int == rhs_int
        if op == "!=":
            return lhs_int != rhs_int
        if op == "<":
            return lhs_int < rhs_int
        if op == "<=":
            return lhs_int <= rhs_int
        if op == ">":
            return lhs_int > rhs_int
        if op == ">=":
            return lhs_int >= rhs_int
    if op in {"==", "!="}:
        lhs_b = _eval_const_bool_cond(lhs_raw)
        rhs_b = _eval_const_bool_cond(rhs_raw)
        if lhs_b is not None and rhs_b is not None:
            return (lhs_b == rhs_b) if op == "==" else (lhs_b != rhs_b)
    return None


def _eval_const_bool_cond(cond: str) -> bool | None:
    s = _strip_balanced_outer_parens_and_braces(cond)
    if not s:
        return None
    or_parts = _split_top_level_bool_op(s, "||")
    if len(or_parts) > 1:
        all_false = True
        for part in or_parts:
            sub = _eval_const_bool_cond(part)
            if sub is True:
                return True
            if sub is None:
                all_false = False
        return False if all_false else None
    and_parts = _split_top_level_bool_op(s, "&&")
    if len(and_parts) > 1:
        saw_unknown = False
        for part in and_parts:
            sub = _eval_const_bool_cond(part)
            if sub is False:
                return None if saw_unknown else False
            if sub is None:
                saw_unknown = True
        return None if saw_unknown else True
    if s.startswith("!") and not s.startswith("!="):
        sub = _eval_const_bool_cond(s[1:])
        return None if sub is None else (not sub)
    if s == "true":
        return True
    if s == "false":
        return False
    return _eval_const_cmp_cond(s)


def _has_top_level_false_and(cond: str) -> bool:
    s = _strip_balanced_outer_parens_and_braces(cond)
    if not s:
        return False
    or_parts = _split_top_level_bool_op(s, "||")
    if len(or_parts) > 1:
        return all(_has_top_level_false_and(p) or _eval_const_bool_cond(p) is False for p in or_parts)
    and_parts = _split_top_level_bool_op(s, "&&")
    if len(and_parts) > 1:
        return any(_eval_const_bool_cond(p) is False for p in and_parts)
    return False


def _is_if_cond_block_brace(body: str, cond_start: int, brace_idx: int) -> bool:
    k = brace_idx - 1
    while k >= cond_start and body[k].isspace():
        k -= 1
    if k < cond_start:
        return True
    ch = body[k]
    if ch in {"!", "&", "|", "=", "<", ">", "+", "-", "*", "/", "%", "^", "~", ":"}:
        return True
    if ch.isalnum() or ch == "_":
        word_start = k
        while word_start > cond_start and (body[word_start - 1].isalnum() or body[word_start - 1] == "_"):
            word_start -= 1
        if word_start >= cond_start + 2 and body[word_start - 2 : word_start] == "r#":
            return False
        return body[word_start : k + 1] in {"const", "unsafe", "async"}
    return False


def _find_if_then_brace(body: str, cond_start: int) -> int:
    n = len(body)
    cur = cond_start
    at_clause_start = True
    in_let_pattern = False
    while cur < n:
        ch = body[cur]
        if ch.isspace():
            cur += 1
            continue
        if at_clause_start:
            at_clause_start = False
            if _LET_KW_PREFIX_RE.match(body, cur) is not None and (
                cur == cond_start or not (body[cur - 1].isalnum() or body[cur - 1] == "_")
            ):
                in_let_pattern = True
                cur += 3
                continue
        if (
            _IF_KW_RE.match(body, cur) is not None
            and (cur == cond_start or not (body[cur - 1].isalnum() or body[cur - 1] == "_"))
            and not (cur >= 2 and body[cur - 2 : cur] == "r#")
            and not body[:cur].rstrip().endswith(".")
        ):
            inner_brace = _find_if_then_brace(body, cur + 2)
            if inner_brace == -1:
                return -1
            inner_then_end = _find_matching_delim(body, inner_brace, "{", "}")
            dead_else = _find_dead_else_chain_end(body, inner_then_end)
            cur = dead_else[1] if dead_else is not None else inner_then_end
            continue
        if body.startswith("&&", cur):
            at_clause_start = True
            in_let_pattern = False
            cur += 2
            continue
        if ch == "(":
            cur = _find_matching_delim(body, cur, "(", ")")
            continue
        if ch == "[":
            cur = _find_matching_delim(body, cur, "[", "]")
            continue
        if ch == "=":
            if cur + 1 < n and body[cur + 1] in {"=", ">"}:
                cur += 2
                continue
            if cur == cond_start or body[cur - 1] not in {"!", "=", "<", ">"}:
                in_let_pattern = False
            cur += 1
            continue
        if ch == "{":
            if in_let_pattern or _is_if_cond_block_brace(body, cond_start, cur):
                cur = _find_matching_delim(body, cur, "{", "}")
                continue
            return cur
        if ch in {";", "}"}:
            return -1
        cur += 1
    return -1


def _find_dead_else_chain_end(body: str, then_end: int) -> tuple[int, int] | None:
    n = len(body)
    em = _ELSE_KW_RE.match(body, then_end)
    if em is None:
        return None
    chain_start = em.start()
    cur_end = then_end
    next_else: re.Match[str] | None = em
    while next_else is not None:
        after_else = next_else.end()
        while after_else < n and body[after_else].isspace():
            after_else += 1
        if after_else >= n:
            return None if cur_end == then_end else (chain_start, cur_end)
        if body[after_else] == "{":
            cur_end = _find_matching_delim(body, after_else, "{", "}")
            return chain_start, cur_end
        if _IF_KW_RE.match(body, after_else) is not None:
            brace_pos = _find_if_then_brace(body, after_else + 2)
            if brace_pos == -1:
                return None if cur_end == then_end else (chain_start, cur_end)
            cur_end = _find_matching_delim(body, brace_pos, "{", "}")
            next_else = _ELSE_KW_RE.match(body, cur_end)
            continue
        return None if cur_end == then_end else (chain_start, cur_end)
    return chain_start, cur_end


def _strip_dead_if_branches(body: str) -> str:
    """Blank out unreachable `if false { ... }` and dead `else` branches inside a body."""
    if "if" not in body:
        return body
    n = len(body)
    out: list[str] = []
    copied = 0
    pos = 0
    while pos < n:
        m = _IF_KW_RE.search(body, pos)
        if m is None:
            break
        if_start = m.start()
        brace_pos = _find_if_then_brace(body, m.end())
        if brace_pos == -1:
            pos = m.end()
            continue
        cond_raw = body[m.end() : brace_pos].strip()
        cond_val = _eval_const_bool_cond(cond_raw)
        then_end = _find_matching_delim(body, brace_pos, "{", "}")
        if cond_val is False:
            if if_start > copied:
                out.append(body[copied:if_start])
            out.append(_blank_preserving_newlines(body[if_start:then_end]))
            copied = then_end
            pos = then_end
            continue
        if cond_val is None and _has_top_level_false_and(cond_raw):
            inner_start = brace_pos + 1
            inner_end = max(inner_start, then_end - 1)
            if inner_start > copied:
                out.append(body[copied:inner_start])
            out.append(_blank_preserving_newlines(body[inner_start:inner_end]))
            copied = inner_end
            pos = then_end
            continue
        if cond_val is True:
            sc_rel_or: int | None = None
            scan_start = m.end()
            scan_end = brace_pos
            while scan_start < scan_end:
                while scan_start < scan_end and body[scan_start].isspace():
                    scan_start += 1
                while scan_end > scan_start and body[scan_end - 1].isspace():
                    scan_end -= 1
                if scan_end - scan_start < 2:
                    break
                if (
                    body[scan_start] == "("
                    and _find_matching_delim(body, scan_start, "(", ")") == scan_end
                ):
                    scan_start += 1
                    scan_end -= 1
                    continue
                if (
                    body[scan_start] == "{"
                    and _find_matching_delim(body, scan_start, "{", "}") == scan_end
                ):
                    if ";" in body[scan_start + 1 : scan_end - 1]:
                        break
                    scan_start += 1
                    scan_end -= 1
                    continue
                head_m = _CONST_OR_UNSAFE_BLOCK_HEAD_RE.match(body, scan_start)
                if head_m is not None and head_m.end() <= scan_end:
                    b_idx = head_m.end() - 1
                    if _find_matching_delim(body, b_idx, "{", "}") == scan_end:
                        if ";" in body[b_idx + 1 : scan_end - 1]:
                            break
                        scan_start = b_idx + 1
                        scan_end -= 1
                        continue
                break

            cond_slice = body[scan_start:scan_end]
            p_d = b_d = c_d = 0
            k_or = 0
            while k_or < len(cond_slice):
                c_or = cond_slice[k_or]
                if c_or == "(":
                    p_d += 1
                elif c_or == ")":
                    p_d = max(0, p_d - 1)
                elif c_or == "[":
                    b_d += 1
                elif c_or == "]":
                    b_d = max(0, b_d - 1)
                elif c_or == "{":
                    c_d += 1
                elif c_or == "}":
                    c_d = max(0, c_d - 1)
                elif (
                    p_d == 0
                    and b_d == 0
                    and c_d == 0
                    and cond_slice.startswith("||", k_or)
                    and (k_or == 0 or cond_slice[k_or - 1] != "|")
                    and (k_or + 2 >= len(cond_slice) or cond_slice[k_or + 2] != "|")
                ):
                    if _eval_const_bool_cond(cond_slice[:k_or]) is True:
                        sc_rel_or = scan_start + k_or
                        break
                    k_or += 2
                    continue
                k_or += 1

            dead_else = _find_dead_else_chain_end(body, then_end)
            if dead_else is not None or sc_rel_or is not None:
                if sc_rel_or is not None:
                    if sc_rel_or > copied:
                        out.append(body[copied:sc_rel_or])
                    out.append(_blank_preserving_newlines(body[sc_rel_or:scan_end]))
                    copied = scan_end
                if dead_else is not None:
                    else_start, else_end = dead_else
                    if brace_pos > copied:
                        out.append(body[copied:brace_pos])
                    out.append(_strip_dead_if_branches(body[brace_pos:then_end]))
                    if else_start > then_end:
                        out.append(body[then_end:else_start])
                    out.append(_blank_preserving_newlines(body[else_start:else_end]))
                    copied = else_end
                    pos = else_end
                    continue
                pos = brace_pos if sc_rel_or is not None else m.end()
                continue
        pos = m.end()
    if copied == 0:
        return body
    if copied < n:
        out.append(body[copied:])
    return "".join(out)


def _split_top_level_use_items(tree_str: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    start = 0
    for idx, ch in enumerate(tree_str):
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            part = tree_str[start:idx].strip()
            if part:
                parts.append(part)
            start = idx + 1
    tail = tree_str[start:].strip()
    if tail:
        parts.append(tail)
    return parts


def _expand_rust_use_tree(prefix: tuple[str, ...], tree_str: str) -> list[tuple[tuple[str, ...], str]]:
    results: list[tuple[tuple[str, ...], str]] = []
    for item in _split_top_level_use_items(tree_str):
        lbrace = item.find("{")
        if lbrace != -1 and item.endswith("}"):
            head = item[:lbrace].strip().rstrip(":")
            sub_segs = tuple(s.strip() for s in head.split("::") if s.strip())
            results.extend(_expand_rust_use_tree(prefix + sub_segs, item[lbrace + 1 : -1]))
            continue
        as_m = re.match(r"^(?P<path>.+?)\s+as\s+(?P<alias>[A-Za-z_][A-Za-z0-9_]*)$", item, re.DOTALL)
        if as_m is not None:
            path_part = as_m.group("path").strip()
            alias: str | None = as_m.group("alias").strip()
        else:
            path_part = item.strip()
            alias = None
        segs = prefix + tuple(s.strip() for s in path_part.split("::") if s.strip())
        if not segs:
            continue
        if segs[-1] == "self":
            base = segs[:-1]
            if base:
                results.append((base, alias or base[-1]))
        elif segs[-1] == "*":
            results.append((segs, "*"))
        else:
            results.append((segs, alias or segs[-1]))
    return results


_USE_STMT_RE = re.compile(r"\buse\s+(?P<tree>[^;]+);", re.DOTALL)
_EXTERN_CRATE_RE = re.compile(
    r"\bextern\s+crate\s+(?:r#)?(?P<orig>[A-Za-z_][A-Za-z0-9_]*)"
    r"(?:\s+as\s+(?:r#)?(?P<alias>[A-Za-z_][A-Za-z0-9_]*))?\s*;"
)
_MOD_OPEN_BRACE_RE = re.compile(r"\bmod\s+(?:r#)?[A-Za-z_][A-Za-z0-9_]*\s*$")
_NESTED_DECL_SCAN_RE = re.compile(
    r"\b(?P<kind>fn|mod|trait|impl|macro_rules|const|static|struct|enum|union|type)\b"
)
_MOD_TYPE_DECL_NAME_RE = re.compile(
    r"\b(?:mod|trait|struct|enum|union|type)\s+(?:r#)?(?P<id>[A-Za-z_][A-Za-z0-9_]*)\b"
)
_CONST_ITEM_DECL_RE = re.compile(r"\s+(?:r#)?(?P<id>[A-Za-z_][A-Za-z0-9_]*)\s*:(?!:)")
_STATIC_ITEM_DECL_RE = re.compile(
    r"\s+(?:mut\s+)?(?:r#)?(?P<id>[A-Za-z_][A-Za-z0-9_]*)\s*:(?!:)"
)
_BRACE_TOK_RE = re.compile(r"[{}]")


def _collect_enclosing_scope_state(
    enclosing_masked: str,
) -> tuple[list[tuple[int, int, tuple[str, ...], str]], list[tuple[int, str, str]], list[tuple[int, str, str]]]:
    """Extract enclosing `(use_entries, extern_crates, item_decls)` tagged with `mod_depth`."""
    transitions: list[tuple[int, int]] = [(0, 0)]
    non_mod_ranges: list[tuple[int, int]] = []
    brace_stack: list[tuple[bool, int]] = []
    cur_mod_depth = 0
    for bm in _BRACE_TOK_RE.finditer(enclosing_masked):
        idx = bm.start()
        if bm.group(0) == "{":
            pre = enclosing_masked[:idx].rstrip()
            is_mod = (
                _MOD_OPEN_BRACE_RE.search(pre) is not None
                and not pre.endswith("r#mod")
            )
            brace_stack.append((is_mod, idx))
            if is_mod:
                cur_mod_depth += 1
                transitions.append((idx, cur_mod_depth))
        elif brace_stack:
            is_mod, open_idx = brace_stack.pop()
            if is_mod:
                cur_mod_depth -= 1
                transitions.append((idx + 1, cur_mod_depth))
            else:
                non_mod_ranges.append((open_idx, idx + 1))

    trans_pos = [t[0] for t in transitions]

    def _depth_at(off: int) -> int:
        i = bisect.bisect_right(trans_pos, off) - 1
        return transitions[max(0, i)][1]

    def _in_non_mod_block(off: int) -> bool:
        return any(s <= off < e for s, e in non_mod_ranges)

    use_entries: list[tuple[int, int, tuple[str, ...], str]] = []
    for m in _USE_STMT_RE.finditer(enclosing_masked):
        stmt_start = max(
            enclosing_masked.rfind(";", 0, m.start()),
            enclosing_masked.rfind("{", 0, m.start()),
            enclosing_masked.rfind("}", 0, m.start()),
        ) + 1
        prefix = enclosing_masked[stmt_start : m.start()].strip()
        if prefix:
            pub_m = _LEADING_PUB_VIS_RE.match(prefix)
            if pub_m is None or prefix[pub_m.end() :].strip():
                continue
        if _in_non_mod_block(m.start()):
            continue
        depth = _depth_at(m.start())
        for segs, bound in _expand_rust_use_tree((), m.group("tree")):
            use_entries.append((m.start(), depth, segs, bound))

    extern_crates: list[tuple[int, str, str]] = []
    for em in _EXTERN_CRATE_RE.finditer(enclosing_masked):
        stmt_start = max(
            enclosing_masked.rfind(";", 0, em.start()),
            enclosing_masked.rfind("{", 0, em.start()),
            enclosing_masked.rfind("}", 0, em.start()),
        ) + 1
        prefix = enclosing_masked[stmt_start : em.start()].strip()
        if prefix:
            pub_m = _LEADING_PUB_VIS_RE.match(prefix)
            if pub_m is None or prefix[pub_m.end() :].strip():
                continue
        if _in_non_mod_block(em.start()):
            continue
        orig = em.group("orig")
        bound = em.group("alias") or orig
        extern_crates.append((_depth_at(em.start()), orig, bound))

    item_decls: list[tuple[int, str, str]] = []
    pos = 0
    n = len(enclosing_masked)
    while pos < n:
        m = _NESTED_DECL_SCAN_RE.search(enclosing_masked, pos)
        if m is None:
            break
        kstart = m.start()
        if kstart >= 2 and enclosing_masked[kstart - 2 : kstart] == "r#":
            pos = m.end()
            continue
        if _in_non_mod_block(kstart):
            pos = m.end()
            continue
        stmt_start = max(
            enclosing_masked.rfind(";", 0, kstart),
            enclosing_masked.rfind("{", 0, kstart),
            enclosing_masked.rfind("}", 0, kstart),
        ) + 1
        prefix = enclosing_masked[stmt_start:kstart].strip()
        kind = m.group("kind")
        if kind in {"impl", "macro_rules"}:
            pos = m.end()
            continue
        depth = _depth_at(kstart)
        if kind in {"fn", "mod", "trait"}:
            if not _is_valid_item_prefix(prefix, kind):
                pos = m.end()
                continue
            if kind == "fn":
                fm = _FN_DECL_NAME_RE.match(enclosing_masked, kstart)
                if fm is not None and fm.group("id") != "_":
                    item_decls.append((depth, kind, fm.group("id")))
            else:
                mm_decl = _MOD_TYPE_DECL_NAME_RE.match(enclosing_masked, kstart)
                if mm_decl is not None and mm_decl.group("id") != "_":
                    item_decls.append((depth, kind, mm_decl.group("id")))
            pos = m.end()
            continue
        rest = prefix
        pub_m = _LEADING_PUB_VIS_RE.match(rest)
        if pub_m is not None:
            rest = rest[pub_m.end() :].strip()
        valid_pref = rest in {"", "default"} if kind in {"type", "const"} else rest == ""
        if not valid_pref:
            pos = m.end()
            continue
        if kind == "const":
            cm = _CONST_ITEM_DECL_RE.match(enclosing_masked, m.end())
            if cm is not None and cm.group("id") not in {"fn", "unsafe", "extern", "trait", "_"}:
                item_decls.append((depth, kind, cm.group("id")))
            pos = m.end()
            continue
        if kind == "static":
            sm = _STATIC_ITEM_DECL_RE.match(enclosing_masked, m.end())
            if sm is not None and sm.group("id") != "_":
                item_decls.append((depth, kind, sm.group("id")))
            pos = m.end()
            continue
        tm = _MOD_TYPE_DECL_NAME_RE.match(enclosing_masked, kstart)
        if tm is not None and tm.group("id") != "_":
            item_decls.append((depth, kind, tm.group("id")))
        pos = m.end()

    return use_entries, extern_crates, item_decls


def _extract_linear_algebra_snf_bindings(
    scoped_masked: str,
    enclosing_masked: str | None = None,
) -> tuple[set[str], set[str], set[str]]:
    """Return unshadowed `(fn_names, snf_mod_aliases, crate_aliases)` imported from `linear_algebra`."""
    scope_src = scoped_masked if enclosing_masked is None else enclosing_masked
    use_entries, extern_crates, item_decls = _collect_enclosing_scope_state(scope_src)
    # Also scan `use` statements inside `scoped_masked` (e.g. inside `body_active`).
    if enclosing_masked is not None:
        enc_use_offs = {u[0] for u in use_entries}
        inner_depth = max([u[1] for u in use_entries] + [d for d, _, _ in item_decls] + [0]) + 1
        for m in _USE_STMT_RE.finditer(scoped_masked):
            if m.start() in enc_use_offs:
                continue
            stmt_start = max(
                scoped_masked.rfind(";", 0, m.start()),
                scoped_masked.rfind("{", 0, m.start()),
                scoped_masked.rfind("}", 0, m.start()),
            ) + 1
            prefix = scoped_masked[stmt_start : m.start()].strip()
            if prefix:
                pub_m = _LEADING_PUB_VIS_RE.match(prefix)
                if pub_m is None or prefix[pub_m.end() :].strip():
                    continue
            for segs, bound in _expand_rust_use_tree((), m.group("tree")):
                use_entries.append((m.start(), inner_depth, segs, bound))

    explicit_crate_la: dict[str, int] = {"linear_algebra": -1}
    explicit_mod_la: dict[str, int] = {}
    explicit_fn_la: dict[str, int] = {}
    glob_mods: dict[str, int] = {}
    glob_fns: dict[str, int] = {}
    non_la_use_max_depth: dict[str, int] = {}
    non_la_type_max_depth: dict[str, int] = {}
    non_la_val_max_depth: dict[str, int] = {}
    non_la_glob_depths: list[int] = []
    la_all_norm_depths: dict[str, int] = {}

    for _, depth, segs, bound in use_entries:
        norm = segs[1:] if segs and segs[0] == "crate" else segs
        if bound == "*":
            if norm == ("linear_algebra", "*"):
                glob_mods["smith_normal_form"] = max(glob_mods.get("smith_normal_form", -1), depth)
                glob_fns["smith_normal_form_checked"] = max(
                    glob_fns.get("smith_normal_form_checked", -1), depth
                )
            elif norm == ("linear_algebra", "smith_normal_form", "*"):
                glob_fns["smith_normal_form_checked"] = max(
                    glob_fns.get("smith_normal_form_checked", -1), depth
                )
            else:
                non_la_glob_depths.append(depth)
            continue

        if norm == ("linear_algebra",):
            explicit_crate_la[bound] = max(explicit_crate_la.get(bound, -1), depth)
        elif norm == ("linear_algebra", "smith_normal_form"):
            explicit_mod_la[bound] = max(explicit_mod_la.get(bound, -1), depth)
        elif norm == ("linear_algebra", "smith_normal_form", "smith_normal_form_checked"):
            explicit_fn_la[bound] = max(explicit_fn_la.get(bound, -1), depth)
        else:
            non_la_use_max_depth[bound] = max(non_la_use_max_depth.get(bound, -1), depth)

        if norm not in {("linear_algebra",)}:
            la_all_norm_depths[bound] = max(la_all_norm_depths.get(bound, -1), depth)

    for depth, orig, bound in extern_crates:
        if orig == "linear_algebra":
            explicit_crate_la[bound] = max(explicit_crate_la.get(bound, -1), depth)
        else:
            non_la_type_max_depth[bound] = max(non_la_type_max_depth.get(bound, -1), depth)

    for depth, kind, ident in item_decls:
        if kind in {"mod", "struct", "enum", "union", "trait", "type"}:
            non_la_type_max_depth[ident] = max(non_la_type_max_depth.get(ident, -1), depth)
        else:
            non_la_val_max_depth[ident] = max(non_la_val_max_depth.get(ident, -1), depth)

    crate_aliases: set[str] = set()
    for alias, d_la in explicit_crate_la.items():
        shadow_d = max(
            non_la_use_max_depth.get(alias, -2),
            non_la_type_max_depth.get(alias, -2),
            la_all_norm_depths.get(alias, -2) if alias == "linear_algebra" else -2,
        )
        if shadow_d < d_la:
            crate_aliases.add(alias)

    snf_mod_aliases: set[str] = set()
    for mod_alias, d_la in explicit_mod_la.items():
        shadow_d = max(
            non_la_use_max_depth.get(mod_alias, -2),
            non_la_type_max_depth.get(mod_alias, -2),
        )
        if shadow_d < d_la:
            snf_mod_aliases.add(mod_alias)
    for mod_alias, d_glob in glob_mods.items():
        shadow_d = max(
            non_la_use_max_depth.get(mod_alias, -2),
            non_la_type_max_depth.get(mod_alias, -2),
        )
        if shadow_d == -2 and not any(ng_d > d_glob for ng_d in non_la_glob_depths):
            snf_mod_aliases.add(mod_alias)

    fn_names: set[str] = set()
    for fn_alias, d_la in explicit_fn_la.items():
        shadow_d = max(
            non_la_use_max_depth.get(fn_alias, -2),
            non_la_val_max_depth.get(fn_alias, -2),
        )
        if shadow_d < d_la:
            fn_names.add(fn_alias)
    for fn_alias, d_glob in glob_fns.items():
        shadow_d = max(
            non_la_use_max_depth.get(fn_alias, -2),
            non_la_val_max_depth.get(fn_alias, -2),
        )
        if shadow_d == -2 and not any(ng_d > d_glob for ng_d in non_la_glob_depths):
            fn_names.add(fn_alias)

    return fn_names, snf_mod_aliases, crate_aliases


def _extract_normal_forms_snf_bindings(
    scoped_masked: str,
    enclosing_masked: str,
) -> tuple[set[str], set[str], set[str], set[str], bool]:
    """Return `(nf_mod_aliases, nf_crate_aliases, nf_fn_aliases, shadowed_non_nf, has_non_nf_glob)`."""
    use_entries, extern_crates, item_decls = _collect_enclosing_scope_state(enclosing_masked)
    enc_use_offs = {u[0] for u in use_entries}
    inner_depth = max([u[1] for u in use_entries] + [d for d, _, _ in item_decls] + [0]) + 1
    for m in _USE_STMT_RE.finditer(scoped_masked):
        if m.start() in enc_use_offs:
            continue
        stmt_start = max(
            scoped_masked.rfind(";", 0, m.start()),
            scoped_masked.rfind("{", 0, m.start()),
            scoped_masked.rfind("}", 0, m.start()),
        ) + 1
        prefix = scoped_masked[stmt_start : m.start()].strip()
        if prefix:
            pub_m = _LEADING_PUB_VIS_RE.match(prefix)
            if pub_m is None or prefix[pub_m.end() :].strip():
                continue
        for segs, bound in _expand_rust_use_tree((), m.group("tree")):
            use_entries.append((m.start(), inner_depth, segs, bound))
    nf_crate_aliases: set[str] = {"normal_forms"}
    nf_mod_aliases: set[str] = set()
    nf_fn_aliases: set[str] = set()
    non_nf_explicit_d: dict[str, int] = {}
    nf_explicit_d: dict[str, int] = {}
    nf_crate_d: dict[str, int] = {"normal_forms": -1}
    nf_mod_d: dict[str, int] = {}
    nf_fn_d: dict[str, int] = {}
    nf_glob_depths: list[int] = []
    non_nf_glob_depths: list[int] = []

    for _, depth, segs, bound in use_entries:
        norm = segs[1:] if segs and segs[0] == "crate" else segs
        is_nf_root = bool(norm) and norm[0] in {"normal_forms", "crate", "super", "self"}
        if bound == "*":
            if is_nf_root:
                nf_glob_depths.append(depth)
            else:
                non_nf_glob_depths.append(depth)
            continue
        if is_nf_root:
            if norm == ("normal_forms",):
                nf_crate_d[bound] = max(nf_crate_d.get(bound, -1), depth)
            elif norm[-1].startswith("compute_smith_normal_form"):
                nf_fn_d[bound] = max(nf_fn_d.get(bound, -1), depth)
            else:
                nf_mod_d[bound] = max(nf_mod_d.get(bound, -1), depth)
            nf_explicit_d[bound] = max(nf_explicit_d.get(bound, -1), depth)
        else:
            non_nf_explicit_d[bound] = max(non_nf_explicit_d.get(bound, -1), depth)

    for depth, orig, bound in extern_crates:
        if orig == "normal_forms":
            nf_crate_d[bound] = max(nf_crate_d.get(bound, -1), depth)
        else:
            non_nf_explicit_d[bound] = max(non_nf_explicit_d.get(bound, -1), depth)

    for depth, _kind, ident in item_decls:
        non_nf_explicit_d[ident] = max(non_nf_explicit_d.get(ident, -1), depth)

    shadowed_non_nf: set[str] = set()
    for ident, sd in non_nf_explicit_d.items():
        if sd >= nf_explicit_d.get(ident, -1):
            shadowed_non_nf.add(ident)

    nf_crate_aliases = {
        c
        for c, d_nf in nf_crate_d.items()
        if non_nf_explicit_d.get(c, -2) < d_nf
    }
    nf_mod_aliases = {
        m
        for m, d_nf in nf_mod_d.items()
        if non_nf_explicit_d.get(m, -2) < d_nf
    }
    nf_fn_aliases = {
        f
        for f, d_nf in nf_fn_d.items()
        if non_nf_explicit_d.get(f, -2) < d_nf
    }
    max_nf_glob = max(nf_glob_depths) if nf_glob_depths else -1
    has_non_nf_glob = any(
        d > max_nf_glob or (d == max_nf_glob and not nf_fn_aliases)
        for d in non_nf_glob_depths
    ) if non_nf_glob_depths and not nf_glob_depths else any(d > max_nf_glob for d in non_nf_glob_depths)
    return nf_mod_aliases, nf_crate_aliases, nf_fn_aliases, shadowed_non_nf, has_non_nf_glob


_PAT_IDENT_RE = re.compile(r"(?:r#)?(?P<id>[A-Za-z_][A-Za-z0-9_]*)")


def _extract_fn_param_idents(params_str: str) -> set[str]:
    """Extract bound parameter identifiers from a Rust `fn` parameter list without type annotations."""
    params: list[str] = []
    p_dep = 0
    b_dep = 0
    c_dep = 0
    a_dep = 0
    start = 0
    for idx, ch in enumerate(params_str):
        if ch == "(":
            p_dep += 1
        elif ch == ")":
            p_dep = max(0, p_dep - 1)
        elif ch == "[":
            b_dep += 1
        elif ch == "]":
            b_dep = max(0, b_dep - 1)
        elif ch == "{":
            c_dep += 1
        elif ch == "}":
            c_dep = max(0, c_dep - 1)
        elif ch == "<":
            a_dep += 1
        elif ch == ">" and (idx == 0 or params_str[idx - 1] not in {"-", "="}):
            a_dep = max(0, a_dep - 1)
        elif ch == "," and p_dep == 0 and b_dep == 0 and c_dep == 0 and a_dep == 0:
            params.append(params_str[start:idx])
            start = idx + 1
    params.append(params_str[start:])

    bound: set[str] = set()
    for raw_param in params:
        p_dep = 0
        b_dep = 0
        c_dep = 0
        a_dep = 0
        colon_idx: int | None = None
        for idx, ch in enumerate(raw_param):
            if ch == "(":
                p_dep += 1
            elif ch == ")":
                p_dep = max(0, p_dep - 1)
            elif ch == "[":
                b_dep += 1
            elif ch == "]":
                b_dep = max(0, b_dep - 1)
            elif ch == "{":
                c_dep += 1
            elif ch == "}":
                c_dep = max(0, c_dep - 1)
            elif ch == "<":
                a_dep += 1
            elif ch == ">" and (idx == 0 or raw_param[idx - 1] not in {"-", "="}):
                a_dep = max(0, a_dep - 1)
            elif (
                ch == ":"
                and p_dep == 0
                and b_dep == 0
                and c_dep == 0
                and a_dep == 0
                and not raw_param.startswith("::", idx)
                and (idx == 0 or raw_param[idx - 1] != ":")
            ):
                colon_idx = idx
                break
        pat = raw_param if colon_idx is None else raw_param[:colon_idx]
        for im in _PAT_IDENT_RE.finditer(pat):
            ident = im.group("id")
            if ident in {"self", "mut", "ref", "_"}:
                continue
            pre = pat[: im.start()].rstrip()
            post = pat[im.end() :].lstrip()
            if pre.endswith("::") or post.startswith("::"):
                continue
            if post.startswith(":"):
                continue
            bound.add(ident)
    return bound


def _extract_inner_use_shadowed_idents(
    body: str,
) -> tuple[set[str], set[str], set[str], bool, bool]:
    """Return `(non_la_idents, non_nf_idents, all_use_idents, has_non_la_glob, has_non_nf_glob)` inside `body`."""
    non_la_idents: set[str] = set()
    non_nf_idents: set[str] = set()
    all_use_idents: set[str] = set()
    has_non_la_glob = False
    has_non_nf_glob = False
    for m in _USE_STMT_RE.finditer(body):
        for segs, bound in _expand_rust_use_tree((), m.group("tree")):
            norm = segs[1:] if segs and segs[0] == "crate" else segs
            is_nf_root = bool(norm) and norm[0] in {"normal_forms", "crate", "super", "self"}
            if bound == "*":
                if norm not in {("linear_algebra", "*"), ("linear_algebra", "smith_normal_form", "*")}:
                    has_non_la_glob = True
                if not is_nf_root:
                    has_non_nf_glob = True
                continue
            all_use_idents.add(bound)
            is_valid_la_snf = norm in {
                ("linear_algebra",),
                ("linear_algebra", "smith_normal_form"),
                ("linear_algebra", "smith_normal_form", "smith_normal_form_checked"),
            }
            if not is_valid_la_snf:
                non_la_idents.add(bound)
            if not is_nf_root:
                non_nf_idents.add(bound)
    return non_la_idents, non_nf_idents, all_use_idents, has_non_la_glob, has_non_nf_glob


_PAT_PREFIX_MOD_RE = re.compile(r"^(?:&+|mut\b|ref\b|box\b)\s*")
_SINGLE_PAT_IDENT_RE = re.compile(r"^(?:r#)?(?P<id>[A-Za-z_][A-Za-z0-9_]*)$")
_LET_STMT_KW_RE = re.compile(r"\blet\b")
_MATCH_STMT_KW_RE = re.compile(r"\bmatch\b")
_FOR_STMT_KW_RE = re.compile(r"\bfor\b")
_IN_KW_BOUND_RE = re.compile(r"\bin\b")
_FN_DECL_NAME_RE = re.compile(r"\bfn\s+(?:r#)?(?P<id>[A-Za-z_][A-Za-z0-9_]*)\b")


def _split_top_level_pat(pat: str, sep: str) -> list[str]:
    parts: list[str] = []
    n = len(pat)
    p_dep = 0
    b_dep = 0
    c_dep = 0
    start = 0
    idx = 0
    while idx < n:
        ch = pat[idx]
        if ch == "(":
            p_dep += 1
        elif ch == ")":
            p_dep = max(0, p_dep - 1)
        elif ch == "[":
            b_dep += 1
        elif ch == "]":
            b_dep = max(0, b_dep - 1)
        elif ch == "{":
            c_dep += 1
        elif ch == "}":
            c_dep = max(0, c_dep - 1)
        elif ch == sep and p_dep == 0 and b_dep == 0 and c_dep == 0:
            parts.append(pat[start:idx])
            start = idx + 1
        idx += 1
    parts.append(pat[start:])
    return parts


def _first_top_level_single_colon(field: str) -> int | None:
    n = len(field)
    p_dep = 0
    b_dep = 0
    c_dep = 0
    idx = 0
    while idx < n:
        ch = field[idx]
        if ch == "(":
            p_dep += 1
        elif ch == ")":
            p_dep = max(0, p_dep - 1)
        elif ch == "[":
            b_dep += 1
        elif ch == "]":
            b_dep = max(0, b_dep - 1)
        elif ch == "{":
            c_dep += 1
        elif ch == "}":
            c_dep = max(0, c_dep - 1)
        elif ch == ":" and p_dep == 0 and b_dep == 0 and c_dep == 0:
            if not field.startswith("::", idx) and (idx == 0 or field[idx - 1] != ":"):
                return idx
            idx += 2
            continue
        idx += 1
    return None


def _extract_rust_pattern_idents(pat: str, *, lowercase_only: bool = False) -> set[str]:
    or_branches = _split_top_level_pat(pat, "|")
    if len(or_branches) > 1:
        out: set[str] = set()
        for br in or_branches:
            if br.strip():
                out.update(_extract_rust_pattern_idents(br, lowercase_only=lowercase_only))
        return out

    s = pat.strip()
    if not s or s == "..":
        return set()

    at_parts = _split_top_level_pat(s, "@")
    if len(at_parts) > 1:
        out = set()
        for part in at_parts:
            out.update(_extract_rust_pattern_idents(part, lowercase_only=lowercase_only))
        return out

    while True:
        pm = _PAT_PREFIX_MOD_RE.match(s)
        if pm is None:
            break
        s = s[pm.end() :].strip()
    if not s or s == "..":
        return set()

    if s.startswith("(") and s.endswith(")") and _find_matching_delim(s, 0, "(", ")") == len(s):
        out = set()
        for elt in _split_top_level_pat(s[1:-1], ","):
            out.update(_extract_rust_pattern_idents(elt, lowercase_only=lowercase_only))
        return out

    if s.startswith("[") and s.endswith("]") and _find_matching_delim(s, 0, "[", "]") == len(s):
        out = set()
        for elt in _split_top_level_pat(s[1:-1], ","):
            out.update(_extract_rust_pattern_idents(elt, lowercase_only=lowercase_only))
        return out

    if s.endswith(")"):
        lp = s.find("(")
        if lp != -1 and _find_matching_delim(s, lp, "(", ")") == len(s):
            out = set()
            for elt in _split_top_level_pat(s[lp + 1 : -1], ","):
                out.update(_extract_rust_pattern_idents(elt, lowercase_only=lowercase_only))
            return out

    if s.endswith("}"):
        lb = s.find("{")
        if lb != -1 and _find_matching_delim(s, lb, "{", "}") == len(s):
            out = set()
            for field in _split_top_level_pat(s[lb + 1 : -1], ","):
                f_str = field.strip()
                if not f_str or f_str == "..":
                    continue
                colon_idx = _first_top_level_single_colon(f_str)
                if colon_idx is not None:
                    out.update(_extract_rust_pattern_idents(f_str[colon_idx + 1 :], lowercase_only=lowercase_only))
                    continue
                sh = f_str
                while True:
                    sm = _PAT_PREFIX_MOD_RE.match(sh)
                    if sm is None:
                        break
                    sh = sh[sm.end() :].strip()
                if "::" in sh or ".." in sh:
                    continue
                im = _SINGLE_PAT_IDENT_RE.match(sh)
                if im is not None:
                    ident = im.group("id")
                    if ident not in {"_", "true", "false"}:
                        out.add(ident)
            return out

    if "::" in s or ".." in s:
        return set()
    im = _SINGLE_PAT_IDENT_RE.match(s)
    if im is not None:
        ident = im.group("id")
        if ident in {"_", "true", "false"}:
            return set()
        if lowercase_only and not (ident[0].islower() or ident[0] == "_"):
            return set()
        return {ident}
    return set()


def _extract_direct_nested_item_idents(body: str) -> set[str]:
    clean = _strip_rust_closures(_strip_dead_if_branches(body))
    n = len(clean)
    item_idents: set[str] = set()
    pos = 1
    while pos < n:
        m = _NESTED_DECL_SCAN_RE.search(clean, pos)
        if m is None:
            break
        kstart = m.start()
        if kstart >= 2 and clean[kstart - 2 : kstart] == "r#":
            pos = m.end()
            continue
        stmt_start = max(
            clean.rfind(";", 0, kstart),
            clean.rfind("{", 0, kstart),
            clean.rfind("}", 0, kstart),
        ) + 1
        prefix = clean[stmt_start:kstart].strip()
        kind = m.group("kind")
        if kind == "macro_rules":
            if prefix:
                pos = m.end()
                continue
            mm = _MACRO_RULES_HEAD_RE.match(clean, m.end())
            if mm is None:
                pos = m.end()
                continue
            delim = mm.group("delim")
            item_end = _find_matching_delim(clean, mm.end() - 1, delim, _MACRO_CLOSE_DELIMS[delim])
            pos = item_end
            continue
        if kind == "impl":
            rest = prefix
            pub_m = _LEADING_PUB_VIS_RE.match(rest)
            if pub_m is not None:
                rest = rest[pub_m.end() :].strip()
            if rest not in {"", "unsafe"}:
                pos = m.end()
                continue
            pos = _scan_rust_item_end(clean, kstart, n)
            continue
        if kind in {"fn", "mod", "trait"}:
            if not _is_valid_item_prefix(prefix, kind):
                pos = m.end()
                continue
            if kind == "fn":
                fm = _FN_DECL_NAME_RE.match(clean, kstart)
                if fm is not None and fm.group("id") != "_":
                    item_idents.add(fm.group("id"))
            else:
                mm_decl = _MOD_TYPE_DECL_NAME_RE.match(clean, kstart)
                if mm_decl is not None and mm_decl.group("id") != "_":
                    item_idents.add(mm_decl.group("id"))
            pos = _scan_rust_item_end(clean, kstart, n)
            continue
        rest = prefix
        pub_m = _LEADING_PUB_VIS_RE.match(rest)
        if pub_m is not None:
            rest = rest[pub_m.end() :].strip()
        valid_pref = rest in {"", "default"} if kind in {"type", "const"} else rest == ""
        if not valid_pref:
            pos = m.end()
            continue
        if kind == "const":
            cm = _CONST_ITEM_DECL_RE.match(clean, m.end())
            if cm is None:
                pos = m.end()
                continue
            ident = cm.group("id")
            if ident in {"fn", "unsafe", "extern", "trait"}:
                pos = m.end()
                continue
            if ident != "_":
                item_idents.add(ident)
            pos = _scan_rust_item_end(clean, kstart, n)
            continue
        if kind == "static":
            sm = _STATIC_ITEM_DECL_RE.match(clean, m.end())
            if sm is None:
                pos = m.end()
                continue
            ident = sm.group("id")
            if ident != "_":
                item_idents.add(ident)
            pos = _scan_rust_item_end(clean, kstart, n)
            continue
        tm = _MOD_TYPE_DECL_NAME_RE.match(clean, kstart)
        if tm is not None and tm.group("id") != "_":
            item_idents.add(tm.group("id"))
        pos = _scan_rust_item_end(clean, kstart, n)
    return item_idents


def _extract_body_bound_idents(body_active: str, nested_fn_idents: frozenset[str] = frozenset()) -> set[str]:
    bound: set[str] = set(nested_fn_idents)
    n = len(body_active)

    for fm in _FN_DECL_NAME_RE.finditer(body_active):
        bound.add(fm.group("id"))

    for lm in _LET_STMT_KW_RE.finditer(body_active):
        lstart = lm.start()
        if lstart >= 2 and body_active[lstart - 2 : lstart] == "r#":
            continue
        cur = lm.end()
        p_dep = 0
        b_dep = 0
        c_dep = 0
        a_dep = 0
        pat_end: int | None = None
        while cur < n:
            ch = body_active[cur]
            if ch == "(":
                p_dep += 1
            elif ch == ")":
                if p_dep == 0:
                    break
                p_dep -= 1
            elif ch == "[":
                b_dep += 1
            elif ch == "]":
                if b_dep == 0:
                    break
                b_dep -= 1
            elif ch == "{":
                c_dep += 1
            elif ch == "}":
                if c_dep == 0:
                    break
                c_dep -= 1
            elif ch == "<":
                a_dep += 1
            elif ch == ">" and (cur == 0 or body_active[cur - 1] not in {"-", "="}):
                a_dep = max(0, a_dep - 1)
            elif p_dep == 0 and b_dep == 0 and c_dep == 0 and a_dep == 0:
                if ch == ":" and not body_active.startswith("::", cur) and (cur == 0 or body_active[cur - 1] != ":"):
                    pat_end = cur
                    break
                if ch == "=":
                    if cur + 1 < n and body_active[cur + 1] in {"=", ">"}:
                        cur += 2
                        continue
                    if cur == 0 or body_active[cur - 1] not in {"!", "=", "<", ">"}:
                        pat_end = cur
                        break
                if ch == ";":
                    pat_end = cur
                    break
            cur += 1
        if pat_end is not None:
            bound.update(_extract_rust_pattern_idents(body_active[lm.end() : pat_end], lowercase_only=False))

    for for_m in _FOR_STMT_KW_RE.finditer(body_active):
        fstart = for_m.start()
        if fstart >= 2 and body_active[fstart - 2 : fstart] == "r#":
            continue
        cur = for_m.end()
        p_dep = 0
        b_dep = 0
        c_dep = 0
        while cur < n:
            ch = body_active[cur]
            if ch == "(":
                p_dep += 1
            elif ch == ")":
                p_dep = max(0, p_dep - 1)
            elif ch == "[":
                b_dep += 1
            elif ch == "]":
                b_dep = max(0, b_dep - 1)
            elif ch == "{":
                c_dep += 1
            elif ch == "}":
                if c_dep == 0:
                    break
                c_dep -= 1
            elif (
                p_dep == 0
                and b_dep == 0
                and c_dep == 0
                and _IN_KW_BOUND_RE.match(body_active, cur) is not None
                and (
                    cur == for_m.end()
                    or not (body_active[cur - 1].isalnum() or body_active[cur - 1] == "_")
                )
            ):
                bound.update(_extract_rust_pattern_idents(body_active[for_m.end() : cur], lowercase_only=False))
                break
            cur += 1

    for mm in _MATCH_STMT_KW_RE.finditer(body_active):
        mstart = mm.start()
        if mstart >= 2 and body_active[mstart - 2 : mstart] == "r#":
            continue
        pre = body_active[:mstart].rstrip()
        if pre.endswith((".", "::")):
            continue
        brace_pos = _find_if_then_brace(body_active, mm.end())
        if brace_pos == -1:
            continue
        match_end = _find_matching_delim(body_active, brace_pos, "{", "}")
        m_end = max(brace_pos + 1, match_end - 1)
        cur = brace_pos + 1
        while cur < m_end:
            while cur < m_end and body_active[cur].isspace():
                cur += 1
            if cur >= m_end:
                break
            pat_start = cur
            p_dep = 0
            b_dep = 0
            c_dep = 0
            guard_pos: int | None = None
            arrow_pos: int | None = None
            while cur < m_end:
                ch = body_active[cur]
                if ch == "(":
                    p_dep += 1
                elif ch == ")":
                    p_dep = max(0, p_dep - 1)
                elif ch == "[":
                    b_dep += 1
                elif ch == "]":
                    b_dep = max(0, b_dep - 1)
                elif ch == "{":
                    c_dep += 1
                elif ch == "}":
                    c_dep = max(0, c_dep - 1)
                elif p_dep == 0 and b_dep == 0 and c_dep == 0:
                    if body_active.startswith("=>", cur):
                        arrow_pos = cur
                        break
                    if (
                        guard_pos is None
                        and _IF_KW_RE.match(body_active, cur) is not None
                        and (cur == pat_start or not (body_active[cur - 1].isalnum() or body_active[cur - 1] == "_"))
                    ):
                        guard_pos = cur
                cur += 1
            if arrow_pos is None:
                break
            pat_end = guard_pos if guard_pos is not None else arrow_pos
            bound.update(_extract_rust_pattern_idents(body_active[pat_start:pat_end], lowercase_only=True))
            cur = arrow_pos + 2
            while cur < m_end and body_active[cur].isspace():
                cur += 1
            if cur < m_end and body_active[cur] == "{":
                cur = min(m_end, _find_matching_delim(body_active, cur, "{", "}"))
                while cur < m_end and body_active[cur].isspace():
                    cur += 1
                if cur < m_end and body_active[cur] == ",":
                    cur += 1
                    continue
                if cur >= m_end or body_active[cur] not in {".", "+", "-", "*", "/", "%", "&", "^", "=", "<", ">", "?"}:
                    continue
            p2 = 0
            b2 = 0
            c2 = 0
            while cur < m_end:
                ch2 = body_active[cur]
                if ch2 == "(":
                    p2 += 1
                elif ch2 == ")":
                    p2 = max(0, p2 - 1)
                elif ch2 == "[":
                    b2 += 1
                elif ch2 == "]":
                    b2 = max(0, b2 - 1)
                elif ch2 == "{":
                    c2 += 1
                elif ch2 == "}":
                    c2 = max(0, c2 - 1)
                elif ch2 == "," and p2 == 0 and b2 == 0 and c2 == 0:
                    cur += 1
                    break
                cur += 1

    return bound


def _build_scoped_masked_view(
    masked: str,
    offset: int,
    brace_pos: int,
    block_end: int,
    body_active: str,
) -> str:
    """Keep top-level, enclosing module/impl items, and `body_active`, blanking unrelated `{...}` blocks."""
    n = len(masked)
    use_ranges: list[tuple[int, int]] = []
    for um in _USE_STMT_RE.finditer(masked):
        stmt_start = max(
            masked.rfind(";", 0, um.start()),
            masked.rfind("{", 0, um.start()),
            masked.rfind("}", 0, um.start()),
        ) + 1
        prefix = masked[stmt_start : um.start()].strip()
        if prefix:
            pub_m = _LEADING_PUB_VIS_RE.match(prefix)
            if pub_m is None or prefix[pub_m.end() :].strip():
                continue
        use_ranges.append((um.start(), um.end()))

    out: list[str] = []
    use_idx = 0
    num_uses = len(use_ranges)

    def _emit_range(start: int, end: int) -> None:
        nonlocal use_idx
        cur = start
        while cur < end:
            if cur == brace_pos:
                out.append(body_active)
                cur = block_end
                continue
            while use_idx < num_uses and use_ranges[use_idx][1] <= cur:
                use_idx += 1
            if use_idx < num_uses and use_ranges[use_idx][0] == cur and use_ranges[use_idx][1] <= end:
                u_end = use_ranges[use_idx][1]
                out.append(masked[cur:u_end])
                cur = u_end
                continue
            ch = masked[cur]
            if ch == "{":
                b_end = min(end, _find_matching_delim(masked, cur, "{", "}"))
                if cur <= offset < b_end:
                    out.append("{")
                    _emit_range(cur + 1, max(cur + 1, b_end - 1))
                    if b_end > cur + 1:
                        out.append("}")
                else:
                    out.append(_blank_preserving_newlines(masked[cur:b_end]))
                cur = b_end
                continue
            out.append(ch)
            cur += 1

    _emit_range(0, n)
    return "".join(out)


def _is_ident_shadowed(
    ident: str,
    *,
    param_idents: frozenset[str] = frozenset(),
    inner_use_idents: frozenset[str] = frozenset(),
    bound_idents: frozenset[str] = frozenset(),
) -> bool:
    return ident in param_idents or ident in inner_use_idents or ident in bound_idents


def _is_delegating_snf_wrapper(
    masked: str,
    name: str,
    offset: int,
    has_local_snf_checked: bool,
    rel_file: str = "",
) -> bool:
    n = len(masked)
    cur = offset + len(name)
    while cur < n and masked[cur].isspace():
        cur += 1
    if cur < n and masked[cur] == "<":
        ang = 1
        cur += 1
        while cur < n and ang > 0:
            ch = masked[cur]
            if ch == "(":
                cur = _find_matching_delim(masked, cur, "(", ")")
                continue
            if ch == "[":
                cur = _find_matching_delim(masked, cur, "[", "]")
                continue
            if ch == "{":
                cur = _find_matching_delim(masked, cur, "{", "}")
                continue
            if ch == "<":
                ang += 1
            elif ch == ">" and (cur == 0 or masked[cur - 1] not in {"-", "="}):
                ang -= 1
            cur += 1
        while cur < n and masked[cur].isspace():
            cur += 1

    param_idents: frozenset[str] = frozenset()
    if cur < n and masked[cur] == "(":
        param_close = _find_matching_delim(masked, cur, "(", ")")
        param_idents = frozenset(_extract_fn_param_idents(masked[cur + 1 : max(cur + 1, param_close - 1)]))
        cur = param_close

    brace_pos = -1
    while cur < n:
        ch = masked[cur]
        if ch == "(":
            cur = _find_matching_delim(masked, cur, "(", ")")
            continue
        if ch == "[":
            cur = _find_matching_delim(masked, cur, "[", "]")
            continue
        if ch == ";":
            return False
        if ch == "{":
            brace_pos = cur
            break
        cur += 1
    if brace_pos == -1:
        return False
    block_end = _find_matching_delim(masked, brace_pos, "{", "}")
    body = masked[brace_pos:block_end]
    nested_item_idents = frozenset(_extract_direct_nested_item_idents(body))
    body_live = _strip_dead_if_branches(_strip_nested_rust_items(body))
    if re.search(r"\b(?:while|loop)\b", body_live) is not None:
        return False
    body_active = _strip_rust_closures(body_live)
    non_la_use_idents, non_nf_use_idents, _all_inner_use, has_non_la_glob, has_non_nf_glob = (
        _extract_inner_use_shadowed_idents(body_active)
    )
    non_la_frozen = frozenset(non_la_use_idents)
    non_nf_frozen = frozenset(non_nf_use_idents)
    bound_idents = frozenset(_extract_body_bound_idents(body_active, nested_item_idents))

    if name == "invariant_factors":
        if has_local_snf_checked:
            return False
        if re.search(r"\bfor\b", body_live) is not None:
            return False
        scoped_masked = _build_scoped_masked_view(masked, offset, brace_pos, block_end, body_active)
        enclosing_masked = _build_scoped_masked_view(masked, offset, brace_pos, block_end, "{}")
        fn_names, snf_mod_aliases, crate_aliases = _extract_linear_algebra_snf_bindings(
            scoped_masked, enclosing_masked
        )
        active_crate_aliases = [
            c
            for c in sorted(crate_aliases)
            if not _is_ident_shadowed(
                c,
                param_idents=param_idents,
                inner_use_idents=non_la_frozen,
                bound_idents=bound_idents,
            )
        ]
        if active_crate_aliases:
            crate_pat = "|".join(re.escape(c) for c in active_crate_aliases)
            for cm in re.finditer(
                rf"(?<![A-Za-z0-9_:])\b(?:{crate_pat})::(?:[A-Za-z_][A-Za-z0-9_]*::)*smith_normal_form_checked\s*\(",
                body_active,
            ):
                if re.search(r"\.\s*$", body_active[: cm.start()]) is None:
                    return True
        if not has_non_la_glob:
            for mod_alias in sorted(snf_mod_aliases):
                if _is_ident_shadowed(
                    mod_alias,
                    param_idents=param_idents,
                    inner_use_idents=non_la_frozen,
                    bound_idents=bound_idents,
                ):
                    continue
                for cm in re.finditer(
                    rf"(?<![A-Za-z0-9_:])\b{re.escape(mod_alias)}::smith_normal_form_checked\s*\(",
                    body_active,
                ):
                    if re.search(r"\.\s*$", body_active[: cm.start()]) is None:
                        return True
            for fn_alias in sorted(fn_names):
                if _is_ident_shadowed(
                    fn_alias,
                    param_idents=param_idents,
                    inner_use_idents=non_la_frozen,
                    bound_idents=bound_idents,
                ):
                    continue
                for cm in re.finditer(rf"(?<![A-Za-z0-9_:])\b{re.escape(fn_alias)}\s*\(", body_active):
                    if re.search(r"\.\s*$", body_active[: cm.start()]) is None:
                        return True
        return False

    if name == "snf":
        if rel_file and not rel_file.startswith("checks/normal_forms/tests/"):
            return False
        sig = masked[offset + len(name) : brace_pos]
        if re.match(r"^\s*\(\s*\)\s*->\s*Value\b", sig) is None:
            return False
        if re.search(r"\bfor\b[\s\S]*\bfor\b", body_live) is not None:
            return False
        scoped_masked = _build_scoped_masked_view(masked, offset, brace_pos, block_end, body_active)
        enclosing_masked = _build_scoped_masked_view(masked, offset, brace_pos, block_end, "{}")
        nf_mod_aliases, nf_crate_aliases, nf_fn_aliases, nf_shadowed_explicit, nf_has_non_nf_glob = (
            _extract_normal_forms_snf_bindings(scoped_masked, enclosing_masked)
        )
        shadowed_top = frozenset(nf_shadowed_explicit)
        call_re = re.compile(
            r"(?<![A-Za-z0-9_])(?P<qual>(?:(?:::)?(?:r#)?[A-Za-z_][A-Za-z0-9_]*\s*::\s*)*)"
            r"(?P<fn>compute_smith_normal_form[a-z0-9_]*)\s*\("
        )
        for cm in call_re.finditer(body_active):
            if re.search(r"\.\s*$", body_active[: cm.start()]) is not None:
                continue
            qual = cm.group("qual")
            fn_called = cm.group("fn")
            if qual:
                clean_qual = qual.strip()
                has_root_colons = clean_qual.startswith("::")
                segs = [s.strip().removeprefix("r#") for s in clean_qual.split("::") if s.strip()]
                if not segs:
                    continue
                lead = segs[0]
                if has_root_colons:
                    if lead in {"normal_forms", "crate"} or (
                        lead in nf_crate_aliases and lead not in shadowed_top
                    ):
                        return True
                    continue
                if lead in {"crate", "super", "self"}:
                    return True
                if (lead in nf_crate_aliases or lead in nf_mod_aliases) and not _is_ident_shadowed(
                    lead,
                    param_idents=param_idents,
                    inner_use_idents=non_nf_frozen,
                    bound_idents=bound_idents | shadowed_top,
                ):
                    return True
                continue
            if (has_non_nf_glob or nf_has_non_nf_glob) and fn_called not in nf_fn_aliases:
                continue
            if _is_ident_shadowed(
                fn_called,
                param_idents=param_idents,
                inner_use_idents=non_nf_frozen,
                bound_idents=bound_idents | shadowed_top,
            ):
                continue
            return True
        for alias in sorted(nf_fn_aliases):
            if _is_ident_shadowed(
                alias,
                param_idents=param_idents,
                inner_use_idents=non_nf_frozen,
                bound_idents=bound_idents | shadowed_top,
            ):
                continue
            for cm in re.finditer(rf"(?<![A-Za-z0-9_:])\b{re.escape(alias)}\s*\(", body_active):
                if re.search(r"\.\s*$", body_active[: cm.start()]) is None:
                    return True
        return False

    return False


def scan_canonical_primitive_duplicates(
    rust_root: Path,
    *,
    include_cfg_test: bool = False,
    include_dot: bool = True,
    allow_n6_cover_standalone_dtos: bool = False,
) -> list[RustScannerHit]:
    """Scan all `.rs` files in `rust_root` for private duplicates of canonical primitives."""
    rs_files = collect_rs_files(rust_root, require_nonempty=False)
    lexed_cache: dict[Path, tuple[str, dict[int, tuple[int, str]]]] = {}
    raw_cache: dict[Path, str] = {rs_path: _read_utf8_no_bom(rs_path) for rs_path in rs_files}

    cfg_test_only_files = (
        set()
        if include_cfg_test
        else _collect_cfg_test_only_files(rs_files, raw_cache, lexed_cache, rust_root=rust_root)
    )

    active_specs = [
        spec for key, spec in CANONICAL_PRIMITIVE_SPECS.items() if include_dot or key != "dot"
    ]
    hits: list[RustScannerHit] = []
    pyjson_spec = CANONICAL_PRIMITIVE_SPECS["pyjson"]
    pyjson_file_hit_dirs: set[str] = {
        rs_path.relative_to(rust_root).as_posix()
        for rs_path in rs_files
        if rs_path.name in {"pyjson.rs", "jsonw.rs", "jsonx.rs"}
        and not _is_owned_by(rs_path.relative_to(rust_root).as_posix(), pyjson_spec.owners)
    }

    for rs_path in rs_files:
        if not include_cfg_test and rs_path.resolve() in cfg_test_only_files:
            continue
        rel_file = rs_path.relative_to(rust_root).as_posix()
        text = raw_cache[rs_path]

        if rel_file in pyjson_file_hit_dirs:
            hits.append(
                RustScannerHit(
                    "duplicate_pyjson",
                    rel_file,
                    1,
                    rs_path.name,
                    f"Non-canonical JSON shim file {rel_file}",
                )
            )

        if _PRIMITIVE_PREFILTER_RE.search(text) is None:
            continue

        lex_entry = lexed_cache.get(rs_path)
        if lex_entry is None:
            lex_entry = _lex_rust_with_spans(text)
        lex_masked = lex_entry[0]
        masked = lex_masked if include_cfg_test else _mask_cfg_test_items(lex_masked)
        masked = _strip_rust_attributes(masked)
        nl_offsets = _newline_offsets(text)
        decls = _iter_rust_item_decls(masked)
        has_local_snf_checked = any(
            d_kind == "fn" and d_name == "smith_normal_form_checked" for d_kind, d_name, _ in decls
        )

        for kind, name, offset in decls:
            line_no = _line_of_offset(nl_offsets, offset)
            for spec in active_specs:
                if kind not in spec.kinds:
                    continue
                if name in spec.excluded_names:
                    continue
                if not spec.symbol_re.match(name):
                    continue
                if _is_owned_by(rel_file, spec.owners):
                    continue
                if allow_n6_cover_standalone_dtos and rel_file in spec.n6_cover_dto_paths:
                    continue
                if (
                    spec.family == "smith_normal_form"
                    and kind == "fn"
                    and name in {"invariant_factors", "snf"}
                    and _is_delegating_snf_wrapper(
                        masked, name, offset, has_local_snf_checked, rel_file
                    )
                ):
                    continue
                if spec.family == "pyjson" and kind == "mod":
                    sibling_rs = (rs_path.parent / f"{name}.rs").relative_to(rust_root).as_posix()
                    if sibling_rs in pyjson_file_hit_dirs:
                        continue
                hits.append(
                    RustScannerHit(
                        f"duplicate_{spec.family}",
                        rel_file,
                        line_no,
                        f"{kind} {name}",
                        f"Duplicate {spec.family} declaration `{kind} {name}` outside {spec.owners}",
                    )
                )

    return hits


def _is_mub_exempt(rel_under_rust: str) -> bool:
    if rel_under_rust in MUB_SHARED_PREREQ_ALLOWLIST:
        return True
    return any(rel_under_rust.startswith(prefix) for prefix in MUB_EXEMPT_PREFIXES)


def scan_mub_containment(
    repo_root: Path,
    *,
    strict_subcrate_layout: bool = True,
) -> list[RustScannerHit]:
    """Verify 100% of MUB implementation lives under lowercase `code/rust/math/mub/`."""
    rust_root = repo_root / "code/rust"
    if not rust_root.is_dir():
        raise TargetResolutionError(f"Missing code/rust directory: {rust_root}")

    hits: list[RustScannerHit] = []
    allowed_mub_subdirs = {*MUB_L1B_SUBDIRS, MUB_BRIDGE_SUBDIR}

    for dirpath, dirnames, filenames in os.walk(rust_root):
        dirnames[:] = sorted(d for d in dirnames if d != "target")
        cur_dir = Path(dirpath)
        rel_dir = _safe_rel(cur_dir, rust_root) or ""
        for name in dirnames:
            if name.lower() == "mub" and name != "mub":
                rel = f"{rel_dir}/{name}".lstrip("/")
                hits.append(
                    RustScannerHit(
                        "mub_case_collision",
                        rel,
                        1,
                        name,
                        f"Uppercase MUB directory collides with lowercase code/rust/math/mub/: {rel}",
                    )
                )

        for fname in sorted(filenames):
            if not (fname.endswith(".rs") or fname == "Cargo.toml"):
                continue
            fpath = cur_dir / fname
            rel = fpath.relative_to(rust_root).as_posix()
            if rel.startswith("math/mub/"):
                continue
            if _is_mub_exempt(rel):
                continue

            if fname == "Cargo.toml":
                data = load_toml_strict(fpath)
                pkg = data.get("package", {})
                pkg_name = str(pkg.get("name", "")) if isinstance(pkg, dict) else ""
                if _MUB_TOKEN_RE.search(rel.lower()) or _MUB_TOKEN_RE.search(pkg_name.lower()):
                    hits.append(
                        RustScannerHit(
                            "mub_outside_canonical_dir",
                            rel,
                            1,
                            pkg_name or fname,
                            f"MUB Cargo manifest outside code/rust/math/mub/: {rel}",
                        )
                    )
                continue

            if _MUB_TOKEN_RE.search(rel.lower()):
                hits.append(
                    RustScannerHit(
                        "mub_outside_canonical_dir",
                        rel,
                        1,
                        fname,
                        f"MUB Rust source file outside code/rust/math/mub/: {rel}",
                    )
                )
                continue

            text = _read_utf8_no_bom(fpath)
            if "mub" not in text.lower():
                continue
            masked = mask_rust_source(text, strip_cfg_test=False, strip_attributes=True)
            nl_offsets = _newline_offsets(text)
            mub_decls: list[tuple[str, str, int]] = list(_iter_rust_item_decls(masked))
            for cm in _MUB_CONST_AND_MACRO_RE.finditer(masked):
                if cm.group("const_name") is not None:
                    mub_decls.append(("const", cm.group("const_name"), cm.start("const_name")))
                elif cm.group("macro_name") is not None:
                    mub_decls.append(("macro", cm.group("macro_name"), cm.start("macro_name")))
            seen_mub_offsets: set[tuple[str, int]] = set()
            for kind, sym, offset in sorted(mub_decls, key=lambda item: item[2]):
                if (sym, offset) in seen_mub_offsets:
                    continue
                seen_mub_offsets.add((sym, offset))
                if _MUB_DECL_NAME_RE.search(sym) is None:
                    continue
                line_no = _line_of_offset(nl_offsets, offset)
                if kind == "mod":
                    parent_rel = fpath.parent.relative_to(rust_root).as_posix()
                    prefix = "" if parent_rel == "." else f"{parent_rel}/"
                    if _is_mub_exempt(f"{prefix}{sym}.rs") or _is_mub_exempt(f"{prefix}{sym}/mod.rs"):
                        continue
                hits.append(
                    RustScannerHit(
                        "mub_outside_canonical_dir",
                        rel,
                        line_no,
                        sym,
                        f"MUB declaration `{sym}` outside code/rust/math/mub/: {rel}",
                    )
                )

    mub_root = rust_root / "math/mub"
    if strict_subcrate_layout:
        if not mub_root.is_dir():
            hits.append(
                RustScannerHit(
                    "mub_subcrate_layout_missing",
                    "math/mub",
                    1,
                    "math/mub",
                    "Missing canonical code/rust/math/mub/ directory",
                )
            )
            return hits

        for entry in sorted(mub_root.iterdir()):
            rel = entry.relative_to(rust_root).as_posix()
            if entry.is_file() and (entry.suffix == ".rs" or entry.name == "Cargo.toml"):
                hits.append(
                    RustScannerHit(
                        "mub_root_loose_file",
                        rel,
                        1,
                        entry.name,
                        f"Loose MUB source/manifest directly at math/mub/ root; expected subcrates: {rel}",
                    )
                )
            elif entry.is_dir() and entry.name not in allowed_mub_subdirs:
                hits.append(
                    RustScannerHit(
                        "mub_unexpected_subdir",
                        rel,
                        1,
                        entry.name,
                        f"Unexpected subdirectory inside code/rust/math/mub/: {entry.name}",
                    )
                )
        for req_sub in MUB_L1B_SUBDIRS:
            if not (mub_root / req_sub / "Cargo.toml").is_file():
                hits.append(
                    RustScannerHit(
                        "mub_subcrate_missing",
                        f"math/mub/{req_sub}/Cargo.toml",
                        1,
                        req_sub,
                        f"Missing required MUB subcrate manifest math/mub/{req_sub}/Cargo.toml",
                    )
                )

    return hits


def scan_n6_cover_guards(rust_root: Path) -> list[str]:
    """Verify `mub_n6_cover` Apache-2.0 license, zero workspace deps, zero-float/zero-Unix guards."""
    errors: list[str] = []
    n6_dir = rust_root / "math/mub/n6_cover"
    mf_path = n6_dir / "Cargo.toml"
    if not mf_path.is_file():
        return [f"Missing n6_cover manifest: {mf_path}"]

    data = load_toml_strict(mf_path)
    pkg = data.get("package", {})
    if not isinstance(pkg, dict) or pkg.get("license") != "Apache-2.0":
        errors.append("math/mub/n6_cover/Cargo.toml must set license = 'Apache-2.0'")

    dep_tables: list[tuple[str, Any]] = [
        (section, data.get(section, {}))
        for section in ("dependencies", "dev-dependencies", "build-dependencies")
    ]
    target_tbl = data.get("target", {})
    if isinstance(target_tbl, dict):
        for cfg_name, cfg_body in sorted(target_tbl.items()):
            if isinstance(cfg_body, dict):
                for section in ("dependencies", "dev-dependencies", "build-dependencies"):
                    dep_tables.append((f"target.{cfg_name}.{section}", cfg_body.get(section, {})))

    for section, deps in dep_tables:
        if isinstance(deps, dict):
            for dep_name, spec in sorted(deps.items()):
                if isinstance(spec, dict) and ("path" in spec or spec.get("workspace") is True):
                    errors.append(
                        f"math/mub/n6_cover/Cargo.toml must have 0 workspace/path deps; found {section}.{dep_name}"
                    )

    lib_tbl = data.get("lib", {})
    lib_rel = lib_tbl.get("path", "src/lib.rs") if isinstance(lib_tbl, dict) else "src/lib.rs"
    lib_path = (n6_dir / str(lib_rel)).resolve()
    if not lib_path.is_relative_to(n6_dir.resolve()):
        errors.append(f"n6_cover [lib].path must live inside math/mub/n6_cover/: {lib_rel}")
    if not lib_path.is_file():
        errors.append(f"n6_cover [lib].path missing on disk: {lib_path}")
    else:
        lib_text = _read_utf8_no_bom(lib_path)
        for req in (
            "#![forbid(unsafe_code)]",
            "#![deny(clippy::float_arithmetic)]",
            "zero_float_and_zero_unix_tokens_in_crate_sources",
        ):
            if req not in lib_text:
                errors.append(f"{lib_path.name} missing required guard `{req}`")

    bins = data.get("bin", [])
    if isinstance(bins, list):
        for entry in bins:
            if isinstance(entry, dict) and isinstance(entry.get("path"), str):
                bin_path = (n6_dir / entry["path"]).resolve()
                if not bin_path.is_relative_to(n6_dir.resolve()):
                    errors.append(f"n6_cover [[bin]].path leaves math/mub/n6_cover/: {entry['path']}")
                elif bin_path.is_file():
                    bin_text = _read_utf8_no_bom(bin_path)
                    for req in ("#![forbid(unsafe_code)]", "#![deny(clippy::float_arithmetic)]"):
                        if req not in bin_text:
                            errors.append(f"{bin_path.name} missing required guard `{req}`")

    rs_sources = list(collect_rs_files(n6_dir, require_nonempty=False))
    if not rs_sources:
        errors.append("No .rs files found inside math/mub/n6_cover/")
    for rs_path in rs_sources:
        raw = _read_utf8_no_bom(rs_path)
        for line_no, line in enumerate(raw.splitlines(), start=1):
            for tok in MUB_N6_FORBIDDEN_TOKENS:
                if tok in line:
                    rel = rs_path.relative_to(rust_root).as_posix()
                    errors.append(f"Forbidden token {tok!r} in {rel}:{line_no}")

    return errors


def scan_twin_crates_and_misplaced_domains(rust_root: Path) -> list[RustScannerHit]:
    """Detect retired twin crates/dirs, misplaced domain modules, and duplicate test SHA-256s."""
    hits: list[RustScannerHit] = []

    retired_dirs = (
        ("twin_crate", "core/ooutwire_primitives", "Retired twin of core/wire_primitives"),
        ("twin_crate", "math/algebraic_fields", "Retired twin of math/linear_algebra & number_theory"),
        ("twin_crate", "math/homology/tfqm", "Retired twin of math/homology"),
        ("twin_crate", "runtime/runtime/quantum", "Retired runtime/quantum twin"),
        ("twin_crate", "platform/runtime/quantum", "Retired platform/runtime/quantum twin"),
        ("legacy_shim_dir", "spine", "Retired code/rust/spine shim directory"),
        ("misplaced_core_domain", "core/certifiers", "certifiers moved to compute/certifiers"),
        ("misplaced_core_domain", "core/replay", "replay moved to compute/replay"),
        ("misplaced_core_domain", "core/wire_primitives/alpha_projection_obstruction", "Misplaced domain in core/"),
        ("misplaced_core_domain", "core/ooutwire_primitives/alpha_projection_obstruction", "Misplaced domain in core/"),
        ("misplaced_math_domain", "math/linear_algebra/regge_exact", "Misplaced physics in math/"),
        ("misplaced_math_domain", "math/operad_theory/kernel", "Misplaced runtime kernel in math/"),
        ("misplaced_math_domain", "math/operad_theory/applications", "Misplaced runtime apps in math/"),
        ("misplaced_math_domain", "math/sheaf_theory/empirical_presheaf", "Empirical presheaf directory in math/"),
        ("misplaced_compute_domain", "functional/operator_theory", "Misplaced QM in functional/"),
        ("misplaced_compute_domain", "compute/functional/operator_theory", "Misplaced QM in compute/functional/"),
        ("misplaced_platform_domain", "platform/runtime/stabilizer", "Misplaced QM stabilizer in platform/"),
        ("misplaced_platform_domain", "runtime/runtime/stabilizer", "Misplaced QM stabilizer in runtime/"),
        (
            "misplaced_platform_domain",
            "platform/runtime/symbol_host_runtime/stabilizer",
            "Misplaced QM stabilizer in platform/runtime/symbol_host_runtime/",
        ),
        (
            "misplaced_platform_domain",
            "runtime/symbol_host_runtime/stabilizer",
            "Misplaced QM stabilizer in runtime/symbol_host_runtime/",
        ),
    )
    for category, rel, detail in retired_dirs:
        if (rust_root / rel).exists():
            hits.append(RustScannerHit(category, rel, 1, rel, detail))

    for parent_rel in ("protocol", "platform/protocol"):
        ep_dir = rust_root / parent_rel / "epistemic_immune_system"
        pfp_dir = rust_root / parent_rel / "pfp_immune"
        if ep_dir.is_dir() and pfp_dir.is_dir():
            hits.append(
                RustScannerHit(
                    "twin_crate",
                    f"{parent_rel}/pfp_immune",
                    1,
                    "dual_immune_crates",
                    f"Simultaneous dual immune crates in {parent_rel}/",
                )
            )

    tests_dir = rust_root / "tests"
    if tests_dir.is_dir():
        for entry in sorted(tests_dir.iterdir()):
            if entry.is_dir() and entry.name.startswith("tfqm_"):
                rel = entry.relative_to(rust_root).as_posix()
                hits.append(
                    RustScannerHit(
                        "orphan_tfqm_test_crate",
                        rel,
                        1,
                        entry.name,
                        f"Retired orphan test crate directory {rel}",
                    )
                )

    misplaced_files = (
        ("misplaced_math_domain", "math/category_theory/density_matrix_functor.rs", "Physics functor in math/"),
        ("misplaced_math_domain", "math/category_theory/agent_functor.rs", "Agent functor in math/"),
        ("misplaced_math_domain", "math/sheaf_theory/epistemic_observer.rs", "Epistemic observer in math/"),
        # 48 extracted domain/physics files in math/information_theory/ (leaving 151 pure-math files allowed)
        (
            "misplaced_math_domain",
            "math/information_theory/information/born_presentation_bridge.rs",
            "Physics bridge in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/causal_order.rs",
            "GR physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/cayley_menger_schlafli.rs",
            "GR physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/discrete_schrodinger_refinement.rs",
            "QM physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/engine_obstruction_gate.rs",
            "WDP gate module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/finite_gravity_obstructions.rs",
            "GR physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/happy_mincut.rs",
            "QM physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/happy_three_readings.rs",
            "QM physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/learning_swarm_stage9.rs",
            "WDP stage module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_bool_key.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_cancellation.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_carrier_kernel.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_count_gap.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_decomposition.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_defect_kind.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_defect_moments.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_diagnostic_quotient.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_evaluator_residual.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_five_trace.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_full_residual.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_global_failure.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_kernel_composition.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_local_dashboard.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_local_quotient.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_metric_definitions.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_minimax.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_ngd_exposure.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_normal_forms.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_one_bit_reconstruction.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_packet_insufficiency.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_signed_balance.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_two_rate_dashboard.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lggr_zero_gate.rs",
            "LGGR domain module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/lorentz_sprinkling_obstruction.rs",
            "GR physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/myrheim_meyer.rs",
            "GR physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/no_signalling_core.rs",
            "QM physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/omega_solvers_terms_gate_bench.rs",
            "WDP gate bench module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/phase_kernels/classical_branch_residual.rs",
            "QM physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/phase_kernels/hbar_turn_quantum.rs",
            "QM physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/phase_kernels/qi_matrix_cayley.rs",
            "QM physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/quantum_stage6.rs",
            "QM physics stage module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/rational_circuit.rs",
            "QM physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/reasoning_gates_stage8.rs",
            "WDP stage module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/regge_renormalization_gate.rs",
            "GR physics module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/information/relativity_stage7.rs",
            "GR physics stage module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/own_language_stage10.rs",
            "WDP stage module in math/information_theory/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/succession/bloch_decay.rs",
            "QM physics module in math/information_theory/succession/",
        ),
        (
            "misplaced_math_domain",
            "math/information_theory/succession/lggr_history.rs",
            "LGGR domain module in math/information_theory/succession/",
        ),
        ("misplaced_compute_domain", "compute/functional/born_probabilities.rs", "QM Born module in compute/"),
        ("misplaced_compute_domain", "functional/born_probabilities.rs", "QM Born module in functional/"),
        ("misplaced_compute_domain", "compute/functional/decoherence.rs", "QM decoherence in compute/"),
        ("misplaced_compute_domain", "functional/decoherence.rs", "QM decoherence in functional/"),
        ("misplaced_compute_domain", "compute/functional/quantum_gaps.rs", "QM gaps in compute/"),
        ("misplaced_compute_domain", "functional/quantum_gaps.rs", "QM gaps in functional/"),
        ("misplaced_compute_domain", "compute/functional/ast_dependency_complex.rs", "AST domain in compute/"),
        ("misplaced_compute_domain", "functional/ast_dependency_complex.rs", "AST domain in functional/"),
        ("misplaced_compute_domain", "compute/solvers/solver_gauge_yang_mills.rs", "Physics solver in compute/"),
        ("misplaced_compute_domain", "solvers/solver_gauge_yang_mills.rs", "Physics solver in solvers/"),
        (
            "misplaced_compute_domain",
            "compute/solvers/solver_quantum_lefschetz_thimble.rs",
            "Physics solver in compute/",
        ),
        ("misplaced_compute_domain", "solvers/solver_quantum_lefschetz_thimble.rs", "Physics solver in solvers/"),
    )
    for category, rel, detail in misplaced_files:
        if (rust_root / rel).is_file():
            hits.append(RustScannerHit(category, rel, 1, Path(rel).name, detail))

    q_cont_path = rust_root / "core/types/q_continuum.rs"
    if q_cont_path.is_file():
        q_text = _read_utf8_no_bom(q_cont_path)
        q_masked = mask_rust_source(q_text, strip_cfg_test=True, strip_attributes=True)
        q_nl = _newline_offsets(q_text)
        witness_fns = [
            (sym_name, offset)
            for kind, sym_name, offset in _iter_rust_item_decls(q_masked)
            if kind == "fn"
            and sym_name in {"qm_holonomy_descent_witnesses", "holonomy_ladder_descent_ledger"}
        ]
        if witness_fns:
            first_sym, first_off = witness_fns[0]
            hits.append(
                RustScannerHit(
                    "misplaced_core_domain",
                    "core/types/q_continuum.rs",
                    _line_of_offset(q_nl, first_off),
                    f"fn {first_sym}",
                    "QM/GR witness functions in core/types/q_continuum.rs belong in sciences/physics/",
                )
            )

    trichotomy_path = rust_root / "core/policy/trichotomy.rs"
    if trichotomy_path.is_file():
        tri_text = _read_utf8_no_bom(trichotomy_path)
        tri_masked = mask_rust_source(tri_text, strip_cfg_test=True, strip_attributes=True)
        tri_nl = _newline_offsets(tri_text)
        for kind, sym_name, offset in _iter_rust_item_decls(tri_masked):
            if kind == "fn" and sym_name == "classify_exact":
                hits.append(
                    RustScannerHit(
                        "misplaced_core_domain",
                        "core/policy/trichotomy.rs",
                        _line_of_offset(tri_nl, offset),
                        "fn classify_exact",
                        "classify_exact in core/policy/trichotomy.rs belongs in compute/functional/",
                    )
                )
                break

    for rs_path in collect_rs_files(rust_root, require_nonempty=False):
        rel = rs_path.relative_to(rust_root).as_posix()
        if rel.startswith("core/") and "meron_" in rs_path.name:
            hits.append(
                RustScannerHit(
                    "misplaced_core_domain",
                    rel,
                    1,
                    rs_path.name,
                    "Meron physics module inside core/",
                )
            )
        elif rel.startswith("math/finite_probability/") and rs_path.name.startswith(
            ("bell_", "rational_bell", "born_", "cabello_", "pfp_")
        ):
            hits.append(
                RustScannerHit(
                    "misplaced_math_domain",
                    rel,
                    1,
                    rs_path.name,
                    "Physics/PFP module inside math/finite_probability/",
                )
            )

    if tests_dir.is_dir():
        sha_groups: dict[str, list[str]] = {}
        for rs_path in collect_rs_files(tests_dir, require_nonempty=False):
            rel = rs_path.relative_to(rust_root).as_posix()
            digest = hashlib.sha256(rs_path.read_bytes()).hexdigest()
            sha_groups.setdefault(digest, []).append(rel)
        for digest, rels in sorted(sha_groups.items()):
            if len(rels) > 1:
                hits.append(
                    RustScannerHit(
                        "duplicate_test_file_sha256",
                        rels[1],
                        1,
                        digest[:12],
                        f"Identical test file bytes across {rels}",
                    )
                )

    return hits


def scan_encoding_and_naming(
    repo_root: Path,
    subpaths: Sequence[str] = ("code/rust",),
) -> list[RustScannerHit]:
    """Verify UTF-8 without BOM, LF line endings, and lowercase naming conventions."""
    hits: list[RustScannerHit] = []
    for sub in subpaths:
        base = repo_root / sub
        if not base.exists():
            hits.append(RustScannerHit("missing_scan_root", sub, 1, sub, f"Scan path missing: {sub}"))
            continue
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = sorted(
                d for d in dirnames if d not in {"target", ".git", ".lake", "__pycache__"}
            )
            cur = Path(dirpath)
            rel_dir_parts = cur.relative_to(base).parts if cur != base else ()
            for dname in dirnames:
                if not _LOWERCASE_NAME_RE.match(dname):
                    rel = (cur / dname).relative_to(repo_root).as_posix()
                    hits.append(
                        RustScannerHit(
                            "uppercase_directory_name",
                            rel,
                            1,
                            dname,
                            f"Directory name violates lowercase rule: {rel}",
                        )
                    )

            for fname in sorted(filenames):
                fpath = cur / fname
                rel = fpath.relative_to(repo_root).as_posix()
                raw = fpath.read_bytes()
                if raw.startswith(b"\xef\xbb\xbf"):
                    hits.append(RustScannerHit("utf8_bom", rel, 1, fname, f"UTF-8 BOM detected: {rel}"))

                if fpath.suffix.lower() not in _BINARY_EXTENSIONS:
                    try:
                        raw.decode("utf-8")
                    except UnicodeDecodeError as exc:
                        hits.append(
                            RustScannerHit(
                                "invalid_utf8",
                                rel,
                                1,
                                fname,
                                f"Invalid UTF-8 in {rel}: {exc}",
                            )
                        )
                    if b"\r\n" in raw:
                        hits.append(
                            RustScannerHit(
                                "crlf_line_ending",
                                rel,
                                1,
                                fname,
                                f"CRLF line ending detected: {rel}",
                            )
                        )

                if fname in _ALLOWED_UPPERCASE_FILENAMES:
                    continue
                if fname.startswith("LICENSE") or fname.endswith((".LICENSE", ".lean")):
                    continue
                if "corpus" in rel_dir_parts and fname.endswith(".md"):
                    continue
                if fname.endswith(".md") and _UPPERCASE_MD_DOC_RE.match(fname):
                    continue
                if not _LOWERCASE_NAME_RE.match(fname):
                    hits.append(
                        RustScannerHit(
                            "uppercase_filename",
                            rel,
                            1,
                            fname,
                            f"Filename violates lowercase naming rule: {rel}",
                        )
                    )

    return hits


def parse_and_validate_directory_moves(
    repo_root: Path,
    *,
    check_targets_exist: bool = True,
    rel_path: str = "code/rust/math/directory_moves.tsv",
) -> DirectoryMovesReport:
    """Validate `code/rust/math/directory_moves.tsv` format, 1-hop invariant, and non-overlap."""
    tsv_path = repo_root / rel_path
    errors: list[str] = []
    rows: list[DirectoryMoveRow] = []

    if not tsv_path.is_file():
        return DirectoryMovesReport(False, (), (f"Missing directory_moves.tsv: {rel_path}",))

    raw = tsv_path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        errors.append("UTF-8 BOM forbidden in directory_moves.tsv")
    if b"\r\n" in raw:
        errors.append("CRLF line endings forbidden in directory_moves.tsv")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return DirectoryMovesReport(False, (), (f"Invalid UTF-8 in directory_moves.tsv: {exc}",))

    lines = [ln for ln in text.splitlines() if ln.strip()]
    if not lines or lines[0] != "previous_directory\tcurrent_directory":
        errors.append("Header line must be exactly 'previous_directory\\tcurrent_directory'")
        return DirectoryMovesReport(False, (), tuple(errors))

    seen_old: set[str] = set()
    for line_no, line in enumerate(lines[1:], start=2):
        parts = line.split("\t")
        if len(parts) != 2:
            errors.append(f"Line {line_no}: expected 2 tab-separated fields, got {len(parts)}")
            continue
        raw_old, raw_new = parts
        if raw_old != raw_old.strip() or raw_new != raw_new.strip():
            errors.append(f"Line {line_no}: leading or trailing whitespace around tab separator")
            continue
        old, new = raw_old, raw_new
        if not old or not new:
            errors.append(f"Line {line_no}: empty field")
            continue
        for label, field in (("old", old), ("new", new)):
            if not field.startswith("code/rust/"):
                errors.append(f"Line {line_no}: {label} must start with 'code/rust/': {field}")
            if (
                field.endswith(("/", "/.", "/.."))
                or "\\" in field
                or "//" in field
                or field in {".", ".."}
                or "/./" in field
                or "/../" in field
            ):
                errors.append(f"Line {line_no}: invalid normalized path for {label}: {field}")
        if old == new:
            errors.append(f"Line {line_no}: self-loop directory move {old}")
        if old in seen_old:
            errors.append(f"Line {line_no}: duplicate source directory {old}")
        seen_old.add(old)
        if new.startswith(old + "/") or old.startswith(new + "/"):
            errors.append(f"Line {line_no}: overlapping directory prefix {old} -> {new}")
        if check_targets_exist and not (repo_root / new).is_dir():
            errors.append(f"Line {line_no}: target directory does not exist: {new}")
        rows.append(DirectoryMoveRow(line_no=line_no, old=old, new=new))

    for row_a in rows:
        for row_b in rows:
            if row_a.line_no == row_b.line_no:
                continue
            if (
                row_a.new == row_b.old
                or row_a.new.startswith(row_b.old + "/")
                or row_b.old.startswith(row_a.new + "/")
                or row_b.old.startswith(row_a.old + "/")
            ):
                errors.append(
                    f"Multi-hop or cross-row overlap between line {row_a.line_no} "
                    f"({row_a.old} -> {row_a.new}) and line {row_b.line_no} ({row_b.old} -> {row_b.new})"
                )

    return DirectoryMovesReport(valid=(len(errors) == 0), rows=tuple(rows), errors=tuple(errors))


def _check_history_entries(entries: Any, label: str, record_rel: str, errors: list[str]) -> None:
    if not isinstance(entries, list) or not entries:
        errors.append(f"{record_rel}: {label} must be a non-empty list")
        return
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"{record_rel}: {label}[{idx}] must be an object")
            continue
        raw_utf8 = entry.get("raw_utf8")
        sha = entry.get("sha256")
        if not isinstance(raw_utf8, str) or not isinstance(sha, str):
            errors.append(f"{record_rel}: {label}[{idx}] missing raw_utf8/sha256")
            continue
        raw_bytes = raw_utf8.encode("utf-8")
        actual_sha = hashlib.sha256(raw_bytes).hexdigest()
        if actual_sha != sha:
            errors.append(f"{record_rel}: {label}[{idx}] sha256 mismatch ({actual_sha} != {sha})")
        if "bytes" in entry and entry["bytes"] != len(raw_bytes):
            errors.append(
                f"{record_rel}: {label}[{idx}] byte length mismatch ({len(raw_bytes)} != {entry['bytes']})"
            )


def verify_governance_records(repo_root: Path) -> GovernanceVerifyReport:
    """Verify `governance/policy.json`, `baseline.json`, canonical records, and sibling conflicts."""
    errors: list[str] = []
    conflicts: list[str] = []
    stale_baseline: list[str] = []

    policy_path = repo_root / "governance/policy.json"
    baseline_path = repo_root / "governance/baseline.json"
    if not policy_path.is_file():
        errors.append("Missing governance/policy.json")
    else:
        policy = load_json_strict(policy_path)
        if not isinstance(policy, dict) or policy.get("schema_version") != "tfqm.governance-policy.v1":
            errors.append("governance/policy.json invalid schema_version")
        else:
            supp = policy.get("support_exceptions", {})
            if isinstance(supp, dict):
                for key in sorted(supp):
                    if str(key).startswith("code/rust/src/"):
                        errors.append(f"Stale code/rust/src/ path in policy.json support_exceptions: {key}")

    if not baseline_path.is_file():
        errors.append("Missing governance/baseline.json")
    else:
        baseline = load_json_strict(baseline_path)
        if not isinstance(baseline, dict) or baseline.get("schema_version") != "tfqm.governance-baseline.v1":
            errors.append("governance/baseline.json invalid schema_version")
        else:
            entries = baseline.get("entries", {})
            if isinstance(entries, dict):
                for rel_key, meta in sorted(entries.items()):
                    if not str(rel_key).startswith("code/rust/"):
                        continue
                    if str(rel_key).startswith("code/rust/src/"):
                        stale_baseline.append(str(rel_key))
                        continue
                    src = repo_root / str(rel_key)
                    if not src.is_file():
                        stale_baseline.append(str(rel_key))
                    elif isinstance(meta, dict) and isinstance(meta.get("sha256"), str):
                        actual = hashlib.sha256(src.read_bytes()).hexdigest()
                        if actual != meta["sha256"]:
                            stale_baseline.append(str(rel_key))

    records_root = repo_root / "governance/rust/records"
    canonical_subjects: set[str] = set()
    records_checked = 0
    if records_root.is_dir():
        for rec_path in sorted(records_root.rglob("record.contract.score.yaml")):
            records_checked += 1
            rec_rel = rec_path.relative_to(repo_root).as_posix()
            sub_rel = rec_path.parent.relative_to(records_root).as_posix()
            expected_subject = f"code/rust/{sub_rel}"
            canonical_subjects.add(expected_subject)
            try:
                doc = load_json_strict(rec_path)
            except (ValueError, json.JSONDecodeError) as exc:
                errors.append(f"{rec_rel}: invalid JSON record: {exc}")
                continue
            if not isinstance(doc, dict):
                errors.append(f"{rec_rel}: record root must be a JSON object")
                continue
            if doc.get("schema_version") != "tfqm.contract-score.v1":
                errors.append(f"{rec_rel}: invalid schema_version {doc.get('schema_version')!r}")
            if doc.get("artifact") != expected_subject:
                errors.append(f"{rec_rel}: artifact {doc.get('artifact')!r} != {expected_subject!r}")

            _check_history_entries(doc.get("contract_history"), "contract_history", rec_rel, errors)
            _check_history_entries(doc.get("scoring_history"), "scoring_history", rec_rel, errors)

            src_path = repo_root / expected_subject
            if not src_path.is_file():
                errors.append(f"{rec_rel}: missing target source file {expected_subject}")
            else:
                live_sha = hashlib.sha256(src_path.read_bytes()).hexdigest()
                contract = doc.get("contract", {})
                art_meta = contract.get("artifact", {}) if isinstance(contract, dict) else {}
                if isinstance(art_meta, dict) and art_meta.get("sha256") not in (None, live_sha):
                    errors.append(f"{rec_rel}: artifact.sha256 mismatch for {expected_subject}")
                scoring_hist = doc.get("scoring_history", [])
                if isinstance(scoring_hist, list) and scoring_hist:
                    latest = scoring_hist[-1]
                    if isinstance(latest, dict) and "bound_sha" in latest and latest["bound_sha"] != live_sha:
                        errors.append(f"{rec_rel}: scoring bound_sha mismatch for {expected_subject}")

        for doc_yaml in sorted(records_root.rglob("record.doc.yaml")):
            sub_rel = doc_yaml.parent.relative_to(records_root).as_posix()
            if not (repo_root / "code/rust" / sub_rel).is_file():
                errors.append(
                    f"{doc_yaml.relative_to(repo_root).as_posix()}: missing source code/rust/{sub_rel}"
                )

    rust_root = repo_root / "code/rust"
    if rust_root.is_dir():
        sibling_records: list[Path] = []
        for dirpath, dirnames, filenames in os.walk(rust_root):
            dirnames[:] = sorted(
                d for d in dirnames if d not in {"target", ".git", ".lake", "__pycache__"}
            )
            base = Path(dirpath)
            for fname in sorted(filenames):
                if fname.endswith(".contract.score.yaml"):
                    sibling_records.append(base / fname)
        sibling_records.sort()
        for sibling in sibling_records:
            sib_rel = sibling.relative_to(repo_root).as_posix()
            subject = None
            with contextlib.suppress(ValueError, json.JSONDecodeError):
                sib_doc = load_json_strict(sibling)
                if isinstance(sib_doc, dict) and isinstance(sib_doc.get("artifact"), str):
                    subject = sib_doc["artifact"]
            if subject is None:
                stem_name = sibling.name[: -len(".contract.score.yaml")]
                cand_rs = sibling.parent / (stem_name if stem_name.endswith(".rs") else f"{stem_name}.rs")
                subject = cand_rs.relative_to(repo_root).as_posix()
            if subject in canonical_subjects:
                conflicts.append(f"Rule::Conflict canonical record + sibling {sib_rel} for {subject}")
            else:
                errors.append(f"Legacy sibling governance record outside records/: {sib_rel}")

    valid = (len(errors) == 0) and (len(conflicts) == 0) and (len(stale_baseline) == 0)
    return GovernanceVerifyReport(
        valid=valid,
        records_checked=records_checked,
        conflicts=tuple(conflicts),
        errors=tuple(errors),
        stale_baseline_entries=tuple(stale_baseline),
    )


_SHELL_BINS = frozenset({"sh", "bash", "zsh", "dash", "ash", "ksh"})
_SHELL_PREFIX_WRAPPERS = frozenset({"env", "exec", "command", "nohup", "timeout", "nice"})
_SHELL_SEP_TOKENS = frozenset({"&&", "||", ";", "&", "|"})
_TIMEOUT_DUR_RE = re.compile(r"^\d+(?:\.\d+)?[smhd]?$")


def _tokenize_shell_str(cmd_str: str) -> list[str]:
    try:
        lx = shlex.shlex(cmd_str, posix=True, punctuation_chars=";|&")
        lx.whitespace_split = True
        return list(lx)
    except ValueError:
        return cmd_str.split()


def _extract_gate_command_lists(run_cmd: Any, *, depth: int = 0) -> list[list[str]]:
    if depth > 8:
        return []
    if isinstance(run_cmd, str):
        tokens = _tokenize_shell_str(run_cmd)
    elif isinstance(run_cmd, list):
        tokens = [str(arg) for arg in run_cmd]
    else:
        return []

    cmds: list[list[str]] = []
    cur: list[str] = []
    for tok in tokens:
        if tok in _SHELL_SEP_TOKENS:
            if cur:
                cmds.append(cur)
                cur = []
        else:
            cur.append(tok)
    if cur:
        cmds.append(cur)

    all_cmds: list[list[str]] = []
    for cmd in cmds:
        all_cmds.append(cmd)
        idx = 0
        while idx < len(cmd):
            tok = cmd[idx]
            wname = Path(tok).name
            if "=" in tok and not tok.startswith("-"):
                idx += 1
                continue
            if wname == "env":
                idx += 1
                while idx < len(cmd):
                    etok = cmd[idx]
                    if etok == "--":
                        idx += 1
                        break
                    if etok in {"-u", "--unset", "-C", "--chdir", "-a", "--argv0"}:
                        idx += 2
                        continue
                    if etok.startswith(("--unset=", "--chdir=", "--argv0=")):
                        idx += 1
                        continue
                    if etok in {"-S", "--split-string"}:
                        if idx + 1 < len(cmd):
                            all_cmds.extend(_extract_gate_command_lists(cmd[idx + 1], depth=depth + 1))
                        idx = len(cmd)
                        break
                    if etok.startswith("--split-string="):
                        all_cmds.extend(
                            _extract_gate_command_lists(etok.split("=", 1)[1], depth=depth + 1)
                        )
                        idx = len(cmd)
                        break
                    if etok.startswith("-S") and len(etok) > 2:
                        all_cmds.extend(_extract_gate_command_lists(etok[2:], depth=depth + 1))
                        idx = len(cmd)
                        break
                    if etok.startswith(("-u", "-C")) and len(etok) > 2:
                        idx += 1
                        continue
                    if etok.startswith("-"):
                        idx += 1
                        continue
                    if "=" in etok:
                        idx += 1
                        continue
                    break
                continue
            if wname == "timeout":
                idx += 1
                while idx < len(cmd):
                    ttok = cmd[idx]
                    if ttok == "--":
                        idx += 1
                        break
                    if ttok in {"-s", "--signal", "-k", "--kill-after"}:
                        idx += 2
                        continue
                    if ttok.startswith(("--signal=", "--kill-after=", "-")):
                        idx += 1
                        continue
                    if _TIMEOUT_DUR_RE.match(ttok):
                        idx += 1
                    break
                continue
            if wname == "nice":
                idx += 1
                while idx < len(cmd):
                    ntok = cmd[idx]
                    if ntok == "--":
                        idx += 1
                        break
                    if ntok in {"-n", "--adjustment"}:
                        idx += 2
                        continue
                    if ntok.startswith(("--adjustment=", "-")):
                        idx += 1
                        continue
                    break
                continue
            if wname == "command":
                idx += 1
                while idx < len(cmd) and cmd[idx] in {"-p", "-v", "-V", "--"}:
                    stop = cmd[idx] == "--"
                    idx += 1
                    if stop:
                        break
                continue
            if wname == "exec":
                idx += 1
                while idx < len(cmd):
                    xtok = cmd[idx]
                    if xtok == "--":
                        idx += 1
                        break
                    if xtok == "-a":
                        idx += 2
                        continue
                    if xtok.startswith("-"):
                        idx += 1
                        continue
                    break
                continue
            if wname in _SHELL_PREFIX_WRAPPERS:
                idx += 1
                continue
            break
        if idx < len(cmd) and Path(cmd[idx]).name in _SHELL_BINS:
            j = idx + 1
            while j < len(cmd):
                flag = cmd[j]
                if flag == "--":
                    break
                if flag in {"-o", "+o"} or (flag.startswith(("-", "+")) and flag.endswith("o")):
                    j += 2
                    continue
                if flag.startswith("-") and "c" in flag[1:]:
                    if j + 1 < len(cmd):
                        inner_idx = j + 2 if cmd[j + 1] == "--" and j + 2 < len(cmd) else j + 1
                        all_cmds.extend(_extract_gate_command_lists(cmd[inner_idx], depth=depth + 1))
                    break
                if not flag.startswith("-"):
                    break
                j += 1
    return all_cmds


def _normalize_gate_repo_path(raw: str) -> tuple[str, bool]:
    cleaned = raw.strip().replace("\\", "/")
    if cleaned.startswith("/") or (len(cleaned) >= 2 and cleaned[1] == ":" and cleaned[0].isalpha()):
        return cleaned, True
    has_dotdot = ".." in [seg for seg in cleaned.split("/") if seg]
    norm = _norm_eval_path(cleaned)
    escaped = norm == ".." or norm.startswith("../") or has_dotdot
    return norm, escaped


def _check_gates_toml_consumer(repo_root: Path) -> ConsumerCheckResult:
    rel = "anomalon/omega_engine_operations/operations/cicd/gates.toml"
    path = repo_root / rel
    if not path.is_file():
        return ConsumerCheckResult(rel, False, (f"Missing {rel}",), {})
    errors: list[str] = []
    data = load_toml_strict(path)
    gates = data.get("gate", [])
    if not isinstance(gates, list) or not gates:
        return ConsumerCheckResult(rel, False, (f"{rel}: missing [[gate]] entries",), {})

    for gate in gates:
        if not isinstance(gate, dict):
            continue
        gid = str(gate.get("id", "<unknown>"))
        run_cmd = gate.get("run", [])
        for run_tokens in _extract_gate_command_lists(run_cmd):
            for idx, arg in enumerate(run_tokens):
                mf: str | None = None
                if arg == "--manifest-path" and idx + 1 < len(run_tokens):
                    mf = run_tokens[idx + 1]
                elif arg.startswith("--manifest-path="):
                    mf = arg.split("=", 1)[1]
                if mf is not None:
                    mf_norm, escaped = _normalize_gate_repo_path(mf)
                    mf_segs = [seg for seg in mf_norm.split("/") if seg]
                    if mf_norm.startswith("code/rust/src/") or (
                        mf_norm.startswith(("code/rust/", "atlas/papers/007")) and "src" in mf_segs
                    ):
                        errors.append(f"gate {gid}: stale code/rust/src/ --manifest-path target {mf}")
                    elif escaped or not mf_norm:
                        errors.append(f"gate {gid}: escaping or invalid --manifest-path target {mf}")
                    elif not (repo_root / mf_norm).is_file():
                        errors.append(f"gate {gid}: missing --manifest-path target {mf}")
        for pat in gate.get("paths", []):
            pat_s, escaped = _normalize_gate_repo_path(str(pat))
            if escaped:
                errors.append(f"gate {gid}: escaping watch path {pat}")
                continue
            pat_segs = [seg for seg in pat_s.split("/") if seg]
            if pat_s.startswith("code/rust/src/") or (
                (pat_s == "code/rust" or pat_s.startswith(("code/rust/", "atlas/papers/007")))
                and "src" in pat_segs
            ):
                errors.append(f"gate {gid}: stale code/rust/src/ path {pat}")
                continue
            if not (pat_s == "code/rust" or pat_s.startswith(("code/rust/", "atlas/papers/007"))):
                continue
            prefix = pat_s.split("*", 1)[0].rstrip("/")
            if prefix and not (repo_root / prefix).exists():
                errors.append(f"gate {gid}: missing watch path base {prefix} (from {pat})")

    return ConsumerCheckResult(rel, len(errors) == 0, tuple(errors), {"gate_count": len(gates)})


def _check_reviewed_language_pairs_consumer(repo_root: Path) -> ConsumerCheckResult:
    rel = "anomalon/omega_engine_operations/operations/dag/taxonomy/reviewed_language_pairs.json"
    path = repo_root / rel
    if not path.is_file():
        return ConsumerCheckResult(rel, False, (f"Missing {rel}",), {})
    errors: list[str] = []
    data = load_json_strict(path)
    if not isinstance(data, list) or not data:
        return ConsumerCheckResult(rel, False, (f"{rel}: expected non-empty JSON array",), {})

    for row in data:
        if not isinstance(row, dict):
            errors.append(f"{rel}: pair row must be a JSON object")
            continue
        pid = str(row.get("pair_id", "<unknown>"))
        rust_info = row.get("rust")
        if not isinstance(rust_info, dict):
            errors.append(f"{pid}: rust binding must be a JSON object")
        else:
            r_path_raw = rust_info.get("path")
            r_path_str = r_path_raw if isinstance(r_path_raw, str) else ""
            if not r_path_str:
                errors.append(f"{pid}: missing rust.path")
            else:
                r_path = repo_root / r_path_str
                if not r_path.is_file():
                    errors.append(f"{pid}: missing rust.path {r_path_str}")
                else:
                    raw_bytes = r_path.read_bytes()
                    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
                    if rust_info.get("sha256") != actual_sha:
                        errors.append(f"{pid}: rust.sha256 mismatch for {r_path_str}")
                    lines = raw_bytes.decode("utf-8", errors="replace").splitlines()
                    syms = rust_info.get("symbols")
                    if not isinstance(syms, list) or not syms:
                        errors.append(f"{pid}: rust.symbols must be a non-empty list")
                    else:
                        for sym in syms:
                            if not isinstance(sym, dict) or not isinstance(sym.get("name"), str) or not sym["name"]:
                                errors.append(f"{pid}: rust.symbols entry missing valid name")
                                continue
                            raw_line = sym.get("line", 0)
                            if isinstance(raw_line, bool) or not isinstance(raw_line, int):
                                errors.append(f"{pid}: rust.symbols entry invalid line {raw_line!r}")
                                continue
                            fq_name = sym["name"]
                            fn_name = fq_name.rsplit("::", 1)[-1]
                            if raw_line <= 0 or raw_line > len(lines) or f"fn {fn_name}" not in lines[raw_line - 1]:
                                errors.append(
                                    f"{pid}: missing `fn {fn_name}` at line {raw_line} of {r_path_str}"
                                )
        ev_list = row.get("evidence")
        if not isinstance(ev_list, list) or not ev_list:
            errors.append(f"{pid}: evidence must be a non-empty list")
            continue
        for ev in ev_list:
            ev_s = str(ev)
            if ev_s and not (repo_root / ev_s).exists():
                errors.append(f"{pid}: missing evidence path {ev_s}")

        manifests = [str(ev) for ev in ev_list if Path(str(ev)).name == "Cargo.toml"]
        if len(manifests) != 1:
            errors.append(f"{pid}: evidence must include exactly 1 Cargo.toml, got {len(manifests)}")
        elif isinstance(rust_info, dict):
            mf_path = repo_root / manifests[0]
            if mf_path.is_file():
                cargo_dir = mf_path.parent.resolve()
                r_path_str = str(rust_info.get("path", ""))
                if r_path_str:
                    r_resolved = (repo_root / r_path_str).resolve()
                    if not r_resolved.is_relative_to(cargo_dir):
                        errors.append(
                            f"{pid}: rust.path {r_path_str} resides outside evidence crate dir {manifests[0]}"
                        )
                mf_doc = load_toml_strict(mf_path)
                lib_tbl = mf_doc.get("lib", {})
                pkg_tbl = mf_doc.get("package", {})
                lib_name = lib_tbl.get("name") if isinstance(lib_tbl, dict) else None
                pkg_name = pkg_tbl.get("name") if isinstance(pkg_tbl, dict) else None
                crate_ident = str(lib_name or pkg_name or "").replace("-", "_")
                syms = rust_info.get("symbols")
                if isinstance(syms, list):
                    for sym in syms:
                        if isinstance(sym, dict) and isinstance(sym.get("name"), str):
                            fq_name = sym["name"]
                            sym_crate = fq_name.split("::", 1)[0]
                            if not crate_ident or sym_crate != crate_ident:
                                errors.append(
                                    f"{pid}: evidence {manifests[0]} crate {crate_ident!r} "
                                    f"does not match symbol crate {sym_crate!r}"
                                )

    return ConsumerCheckResult(rel, len(errors) == 0, tuple(errors), {"pair_count": len(data)})


def _check_mub_ownership_consumer(repo_root: Path) -> ConsumerCheckResult:
    rel = "code/rust/core/contracts/mub_domain_ownership.rs"
    path = repo_root / rel
    if not path.is_file():
        return ConsumerCheckResult(rel, False, (f"Missing {rel}",), {})
    text = _read_utf8_no_bom(path)
    errors: list[str] = []
    if "validate_mub_ownership_contract_v1" not in text:
        errors.append(f"{rel}: missing validate_mub_ownership_contract_v1")
    for stale in ("engine_quantum_physics::mub", "gtoc_gtla"):
        if stale in text:
            errors.append(f"{rel}: contains stale identifier {stale!r}")
    return ConsumerCheckResult(rel, len(errors) == 0, tuple(errors), {})


def _norm_eval_path(raw: str) -> str:
    cleaned = raw.strip().replace("\\", "/")
    if not cleaned:
        return ""
    while "//" in cleaned:
        cleaned = cleaned.replace("//", "/")
    parts: list[str] = []
    for seg in cleaned.split("/"):
        if not seg or seg == ".":
            continue
        if seg == ".." and parts and parts[-1] != ".." and not parts[-1].startswith("<"):
            parts.pop()
        else:
            parts.append(seg)
    return "/".join(parts)


def _ast_attr_chain(node: ast.AST) -> str:
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        base = _ast_attr_chain(node.value)
        return f"{base}.{node.attr}" if base else node.attr
    if isinstance(node, ast.Subscript):
        return _ast_attr_chain(node.value)
    return "expr"


def _is_computed_path_expr(node: ast.AST) -> bool:
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        return True
    if isinstance(node, ast.Call):
        func = node.func
        if isinstance(func, ast.Name) and func.id in {"Path", "PurePath", "PurePosixPath", "PosixPath"}:
            return True
        if isinstance(func, ast.Attribute) and func.attr in {
            "Path",
            "PurePath",
            "PurePosixPath",
            "PosixPath",
            "join",
            "joinpath",
        }:
            return True
        if isinstance(func, ast.Name) and func.id in {"str", "fspath"} and len(node.args) == 1:
            return _is_computed_path_expr(node.args[0])
        if isinstance(func, ast.Attribute) and func.attr == "fspath" and len(node.args) == 1:
            return _is_computed_path_expr(node.args[0])
        if isinstance(func, ast.Attribute) and func.attr in {"resolve", "absolute", "as_posix"} and not node.args:
            return _is_computed_path_expr(func.value)
    return False


def _eval_ast_path_expr(
    node: ast.AST,
    env: Mapping[str, str],
    *,
    var_types: Mapping[str, str] | None = None,
    class_attr_values: Mapping[str, Mapping[str, str]] | None = None,
) -> str | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        val = node.value
        if any(ch in val for ch in (" ", "\t", "\n", "\r")):
            return None
        return val.replace("\\", "/")
    if isinstance(node, ast.JoinedStr):
        buf: list[str] = []
        for part in node.values:
            if isinstance(part, ast.Constant) and isinstance(part.value, str):
                if any(ch in part.value for ch in (" ", "\t", "\n", "\r")):
                    return None
                buf.append(part.value.replace("\\", "/"))
            elif isinstance(part, ast.FormattedValue):
                if part.format_spec is not None or part.conversion != -1:
                    return None
                pv = _eval_ast_path_expr(
                    part.value, env, var_types=var_types, class_attr_values=class_attr_values
                )
                if pv is None:
                    return None
                buf.append(pv)
            else:
                return None
        joined = "".join(buf)
        return _norm_eval_path(joined) if "/" in joined or "\\" in joined else joined
    if isinstance(node, ast.Name):
        return env.get(node.id, f"<{node.id}>")
    if isinstance(node, ast.Attribute):
        chain = _ast_attr_chain(node)
        if chain in env:
            return env[chain]
        if class_attr_values is not None:
            if isinstance(node.value, ast.Name):
                cls_name = (
                    node.value.id
                    if node.value.id in class_attr_values
                    else (var_types.get(node.value.id) if var_types is not None else None)
                )
                if cls_name and node.attr in class_attr_values.get(cls_name, {}):
                    return class_attr_values[cls_name][node.attr]
            elif (
                isinstance(node.value, ast.Call)
                and isinstance(node.value.func, ast.Name)
                and node.value.func.id in class_attr_values
                and node.attr in class_attr_values[node.value.func.id]
            ):
                return class_attr_values[node.value.func.id][node.attr]
            elif isinstance(node.value, ast.Attribute) and var_types is not None:
                base_chain = _ast_attr_chain(node.value)
                cls_name = var_types.get(base_chain)
                if cls_name and node.attr in class_attr_values.get(cls_name, {}):
                    return class_attr_values[cls_name][node.attr]
        return f"<{chain}>"
    if isinstance(node, ast.Subscript):
        chain = _ast_attr_chain(node)
        return env.get(chain, f"<{chain}>")
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        left = _eval_ast_path_expr(
            node.left, env, var_types=var_types, class_attr_values=class_attr_values
        )
        right = _eval_ast_path_expr(
            node.right, env, var_types=var_types, class_attr_values=class_attr_values
        )
        if left is not None and right is not None:
            return f"{left}{right}"
        return None
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        left = _eval_ast_path_expr(
            node.left, env, var_types=var_types, class_attr_values=class_attr_values
        )
        right = _eval_ast_path_expr(
            node.right, env, var_types=var_types, class_attr_values=class_attr_values
        )
        if left is not None and right is not None:
            return _norm_eval_path(f"{left.rstrip('/')}/{right.lstrip('/')}")
        return None
    if isinstance(node, ast.Call):
        func = node.func
        is_path_ctor = (
            isinstance(func, ast.Name) and func.id in {"Path", "PurePath", "PurePosixPath", "PosixPath"}
        ) or (
            isinstance(func, ast.Attribute)
            and func.attr in {"Path", "PurePath", "PurePosixPath", "PosixPath", "join"}
        )
        is_joinpath = isinstance(func, ast.Attribute) and func.attr == "joinpath"
        if is_path_ctor or is_joinpath:
            parts: list[str] = []
            if is_joinpath and isinstance(func, ast.Attribute):
                base_val = _eval_ast_path_expr(
                    func.value, env, var_types=var_types, class_attr_values=class_attr_values
                )
                if base_val is None:
                    return None
                parts.append(base_val)
            for arg in node.args:
                arg_val = _eval_ast_path_expr(
                    arg, env, var_types=var_types, class_attr_values=class_attr_values
                )
                if arg_val is None:
                    return None
                parts.append(arg_val)
            if not parts:
                return None
            joined = "/".join(p.rstrip("/") if i == 0 else p.strip("/") for i, p in enumerate(parts))
            return _norm_eval_path(joined)
        if isinstance(func, ast.Name) and func.id in {"str", "fspath"} and len(node.args) == 1:
            return _eval_ast_path_expr(
                node.args[0], env, var_types=var_types, class_attr_values=class_attr_values
            )
        if isinstance(func, ast.Attribute) and func.attr == "fspath" and len(node.args) == 1:
            return _eval_ast_path_expr(
                node.args[0], env, var_types=var_types, class_attr_values=class_attr_values
            )
        if isinstance(func, ast.Attribute) and func.attr in {"resolve", "absolute", "as_posix"} and not node.args:
            return _eval_ast_path_expr(
                func.value, env, var_types=var_types, class_attr_values=class_attr_values
            )
    return None


def _extract_target_names(target: ast.AST) -> list[str]:
    if isinstance(target, ast.Name):
        return [target.id]
    if isinstance(target, ast.Starred):
        return _extract_target_names(target.value)
    if isinstance(target, (ast.Tuple, ast.List)):
        out: list[str] = []
        for elt in target.elts:
            out.extend(_extract_target_names(elt))
        return out
    return []


def _extract_target_attrs(target: ast.AST) -> list[str]:
    if isinstance(target, ast.Attribute):
        return [target.attr]
    if isinstance(target, ast.Starred):
        return _extract_target_attrs(target.value)
    if isinstance(target, (ast.Tuple, ast.List)):
        out: list[str] = []
        for elt in target.elts:
            out.extend(_extract_target_attrs(elt))
        return out
    return []


def _match_unpack_elements(
    target_elts: Sequence[ast.AST],
    value_elts: Sequence[ast.AST],
) -> tuple[list[tuple[ast.AST, ast.AST]], ast.AST | None, list[ast.AST]] | None:
    starred_idxs = [i for i, e in enumerate(target_elts) if isinstance(e, ast.Starred)]
    if not starred_idxs:
        if len(target_elts) == len(value_elts):
            return list(zip(target_elts, value_elts, strict=True)), None, []
        return None
    if len(starred_idxs) > 1 or len(value_elts) < len(target_elts) - 1:
        return None
    s_idx = starred_idxs[0]
    suffix_len = len(target_elts) - 1 - s_idx
    mid_end = len(value_elts) - suffix_len
    pairs: list[tuple[ast.AST, ast.AST]] = list(zip(target_elts[:s_idx], value_elts[:s_idx], strict=True))
    if suffix_len > 0:
        pairs.extend(zip(target_elts[s_idx + 1 :], value_elts[mid_end:], strict=True))
    return pairs, target_elts[s_idx], list(value_elts[s_idx:mid_end])


def _bind_target_env(
    target: ast.AST,
    value: ast.AST,
    env: dict[str, str],
    *,
    var_types: Mapping[str, str] | None = None,
    class_attr_values: Mapping[str, Mapping[str, str]] | None = None,
) -> list[tuple[str, bool]]:
    """Bind assignment target(s) in `env`, returning `[(name, is_computed_path)]`."""
    if isinstance(target, ast.Name):
        bound = _eval_ast_path_expr(
            value, env, var_types=var_types, class_attr_values=class_attr_values
        )
        is_comp = _is_computed_path_expr(value)
        if bound is not None:
            env[target.id] = bound
        return [(target.id, is_comp)]
    if isinstance(target, ast.Attribute):
        chain = _ast_attr_chain(target)
        bound = _eval_ast_path_expr(
            value, env, var_types=var_types, class_attr_values=class_attr_values
        )
        is_comp = _is_computed_path_expr(value)
        if bound is not None:
            env[chain] = bound
        return [(chain, is_comp)]
    if isinstance(target, (ast.Tuple, ast.List)) and isinstance(value, (ast.Tuple, ast.List)):
        matched = _match_unpack_elements(target.elts, value.elts)
        if matched is not None:
            pairs, star_target, _ = matched
            bound_pairs: list[tuple[str, bool]] = []
            for t_elt, v_elt in pairs:
                bound_pairs.extend(
                    _bind_target_env(
                        t_elt,
                        v_elt,
                        env,
                        var_types=var_types,
                        class_attr_values=class_attr_values,
                    )
                )
            if star_target is not None:
                bound_pairs.extend([(n, False) for n in _extract_target_names(star_target)])
            return bound_pairs
    return [(n, _is_computed_path_expr(value)) for n in _extract_target_names(target)]


def _eval_const_item(
    node: ast.AST,
    env: Mapping[str, str],
    computed_vars: frozenset[str],
    *,
    var_types: Mapping[str, str] | None = None,
    class_attr_values: Mapping[str, Mapping[str, str]] | None = None,
) -> tuple[Any, Any]:
    if isinstance(node, (ast.Tuple, ast.List)):
        vals: list[Any] = []
        comps: list[Any] = []
        for elt in node.elts[:32]:
            val, comp = _eval_const_item(
                elt,
                env,
                computed_vars,
                var_types=var_types,
                class_attr_values=class_attr_values,
            )
            vals.append(val)
            comps.append(comp)
        return tuple(vals), tuple(comps)
    ev = _eval_ast_path_expr(node, env, var_types=var_types, class_attr_values=class_attr_values)
    if ev is not None:
        is_comp = _is_computed_path_expr(node) or (
            isinstance(node, ast.Name) and node.id in computed_vars
        )
        return ev, is_comp
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        return str(node.value), False
    return None, False


def _eval_const_iterable_items(
    node: ast.AST,
    env: Mapping[str, str],
    seq_env: Mapping[str, list[tuple[Any, Any]]],
    computed_vars: frozenset[str] = frozenset(),
    *,
    var_types: Mapping[str, str] | None = None,
    class_attr_values: Mapping[str, Mapping[str, str]] | None = None,
) -> list[tuple[Any, Any]]:
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        items: list[tuple[Any, Any]] = []
        for elt in node.elts[:32]:
            val, comp = _eval_const_item(
                elt,
                env,
                computed_vars,
                var_types=var_types,
                class_attr_values=class_attr_values,
            )
            if val is not None:
                items.append((val, comp))
        return items
    if isinstance(node, ast.Name) and node.id in seq_env:
        return list(seq_env[node.id])
    return []


def _bind_loop_target(
    target: ast.AST,
    val: Any,
    comp: Any,
    env: dict[str, str],
    computed_vars: set[str],
) -> bool:
    if isinstance(target, ast.Name):
        if isinstance(val, str):
            env[target.id] = val
            if comp is True:
                computed_vars.add(target.id)
            else:
                computed_vars.discard(target.id)
            return True
        return val is None
    if (
        isinstance(target, (ast.Tuple, ast.List))
        and isinstance(val, tuple)
        and isinstance(comp, tuple)
        and len(target.elts) == len(val)
        and len(val) == len(comp)
    ):
        for t_elt, v_elt, c_elt in zip(target.elts, val, comp, strict=True):
            if not _bind_loop_target(t_elt, v_elt, c_elt, env, computed_vars):
                return False
        return True
    return False


def _is_broad_mub_dir_path(ep: str) -> bool:
    norm = ep.rstrip("/")
    return norm == "code/rust/math/mub" or norm.endswith("/code/rust/math/mub")


@dataclass(frozen=True)
class _AstConsumerFacts:
    all_paths: tuple[str, ...]
    active_paths: tuple[str, ...]
    active_computed_paths: tuple[str, ...]
    all_strings: tuple[str, ...]
    active_strings: tuple[str, ...]
    broad_mub_traversed: bool
    has_functions: bool


def _collect_ast_consumer_facts(text: str) -> _AstConsumerFacts:
    """Evaluate AST path expressions, computed path origins, strings, and broad-MUB traversal."""
    tree = ast.parse(text)
    doc_ids: set[int] = set()
    for node in ast.walk(tree):
        body = getattr(node, "body", None)
        if (
            isinstance(body, list)
            and body
            and isinstance(body[0], ast.Expr)
            and isinstance(body[0].value, ast.Constant)
            and isinstance(body[0].value.value, str)
        ):
            doc_ids.add(id(body[0].value))

    fn_nodes = [
        node
        for node in ast.walk(tree)
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
    ]
    class_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.ClassDef)]
    class_names = {c.name for c in class_nodes}
    class_bases: dict[str, list[str]] = {
        c.name: [b.id for b in c.bases if isinstance(b, ast.Name) and b.id in class_names]
        for c in class_nodes
    }
    has_functions = bool(fn_nodes)
    referenced_names: set[str] = set()
    referenced_attr_names: set[str] = set()
    per_class_loads: dict[str, set[str]] = {cname: set() for cname in class_names}
    untyped_external_loads: set[str] = set()

    def _infer_assigned_class(val: ast.AST, ann: ast.AST | None = None) -> str | None:
        if isinstance(ann, ast.Name) and ann.id in class_names:
            return ann.id
        if isinstance(val, ast.Call) and isinstance(val.func, ast.Name) and val.func.id in class_names:
            return val.func.id
        return None

    def _collect_load_refs(
        node: ast.AST,
        *,
        current_class: str | None,
        var_types: Mapping[str, str],
        untyped_params: frozenset[str] = frozenset(),
        skip_nested_defs: bool = True,
        record_names: bool = True,
        allow_untyped: bool = True,
    ) -> None:
        if skip_nested_defs and isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return
        if record_names and isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            referenced_names.add(node.id)
        elif isinstance(node, ast.Attribute) and isinstance(node.ctx, ast.Load):
            val = node.value
            if isinstance(val, ast.Name):
                if val.id in {"self", "cls"}:
                    if current_class is not None:
                        per_class_loads[current_class].add(node.attr)
                elif val.id in class_names:
                    per_class_loads[val.id].add(node.attr)
                elif val.id in var_types:
                    per_class_loads[var_types[val.id]].add(node.attr)
                elif val.id in untyped_params:
                    pass
                elif current_class is None and allow_untyped:
                    untyped_external_loads.add(node.attr)
                    referenced_attr_names.add(node.attr)
            elif isinstance(val, ast.Call) and isinstance(val.func, ast.Name) and val.func.id in class_names:
                per_class_loads[val.func.id].add(node.attr)
            elif isinstance(val, ast.Attribute):
                chain = _ast_attr_chain(val)
                if current_class is not None and chain.startswith(("self.", "cls.")):
                    scoped_key = f"{current_class}.{chain.split('.', 1)[1]}"
                else:
                    scoped_key = chain
                root_name = chain.split(".", 1)[0]
                if scoped_key in var_types:
                    per_class_loads[var_types[scoped_key]].add(node.attr)
                elif root_name in untyped_params:
                    pass
                elif current_class is None and allow_untyped:
                    untyped_external_loads.add(node.attr)
                    referenced_attr_names.add(node.attr)
            elif current_class is None and allow_untyped:
                untyped_external_loads.add(node.attr)
                referenced_attr_names.add(node.attr)
        for child in ast.iter_child_nodes(node):
            _collect_load_refs(
                child,
                current_class=current_class,
                var_types=var_types,
                untyped_params=untyped_params,
                skip_nested_defs=True,
                record_names=record_names,
                allow_untyped=allow_untyped,
            )

    def _scan_scope_stmts(
        stmts: Sequence[ast.stmt],
        *,
        current_class: str | None,
        var_types: dict[str, str],
        untyped_params: frozenset[str] = frozenset(),
        is_module_root: bool = False,
    ) -> None:
        for st in stmts:
            if isinstance(st, ast.ClassDef):
                cls_vars = dict(var_types)
                cls_vars["self"] = st.name
                cls_vars["cls"] = st.name
                _scan_scope_stmts(
                    st.body,
                    current_class=st.name,
                    var_types=cls_vars,
                    untyped_params=frozenset(),
                )
            elif isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
                fn_vars = dict(var_types)
                fn_untyped = set(untyped_params)
                all_args = [*st.args.posonlyargs, *st.args.args, *st.args.kwonlyargs]
                if st.args.vararg is not None:
                    all_args.append(st.args.vararg)
                if st.args.kwarg is not None:
                    all_args.append(st.args.kwarg)
                if current_class is not None and all_args and all_args[0].arg in {"self", "cls"}:
                    fn_vars[all_args[0].arg] = current_class
                    fn_untyped.discard(all_args[0].arg)
                for arg in all_args:
                    if isinstance(arg.annotation, ast.Name) and arg.annotation.id in class_names:
                        fn_vars[arg.arg] = arg.annotation.id
                        fn_untyped.discard(arg.arg)
                    elif not (
                        current_class is not None
                        and all_args
                        and arg is all_args[0]
                        and arg.arg in {"self", "cls"}
                    ):
                        fn_untyped.add(arg.arg)
                _scan_scope_stmts(
                    st.body,
                    current_class=current_class,
                    var_types=fn_vars,
                    untyped_params=frozenset(fn_untyped),
                )
            elif isinstance(st, ast.Assign):
                _collect_load_refs(
                    st.value,
                    current_class=current_class,
                    var_types=var_types,
                    untyped_params=untyped_params,
                    record_names=not is_module_root,
                    allow_untyped=not is_module_root,
                )
                inferred = _infer_assigned_class(st.value)
                for tgt in st.targets:
                    _collect_load_refs(
                        tgt,
                        current_class=current_class,
                        var_types=var_types,
                        untyped_params=untyped_params,
                        record_names=not is_module_root,
                        allow_untyped=not is_module_root,
                    )
                    if inferred is not None:
                        if isinstance(tgt, ast.Name):
                            var_types[tgt.id] = inferred
                        elif (
                            current_class is not None
                            and isinstance(tgt, ast.Attribute)
                            and isinstance(tgt.value, ast.Name)
                            and tgt.value.id in {"self", "cls", current_class}
                        ):
                            var_types[f"{current_class}.{tgt.attr}"] = inferred
            elif isinstance(st, ast.AnnAssign):
                if st.value is not None:
                    _collect_load_refs(
                        st.value,
                        current_class=current_class,
                        var_types=var_types,
                        untyped_params=untyped_params,
                        record_names=not is_module_root,
                        allow_untyped=not is_module_root,
                    )
                inferred = (
                    _infer_assigned_class(st.value, st.annotation)
                    if st.value is not None
                    else (
                        st.annotation.id
                        if isinstance(st.annotation, ast.Name) and st.annotation.id in class_names
                        else None
                    )
                )
                if inferred is not None and isinstance(st.target, ast.Name):
                    var_types[st.target.id] = inferred
            else:
                for child in ast.iter_child_nodes(st):
                    if isinstance(child, ast.expr):
                        _collect_load_refs(
                            child,
                            current_class=current_class,
                            var_types=var_types,
                            untyped_params=untyped_params,
                        )
                for field_name in ("body", "orelse", "finalbody"):
                    sub_stmts = getattr(st, field_name, None)
                    if isinstance(sub_stmts, list):
                        _scan_scope_stmts(
                            sub_stmts,
                            current_class=current_class,
                            var_types=var_types,
                            untyped_params=untyped_params,
                        )
                handlers = getattr(st, "handlers", None)
                if isinstance(handlers, list):
                    for h in handlers:
                        _scan_scope_stmts(
                            h.body,
                            current_class=current_class,
                            var_types=var_types,
                            untyped_params=untyped_params,
                        )

    _scan_scope_stmts(tree.body, current_class=None, var_types={}, is_module_root=True)
    changed = True
    while changed:
        changed = False
        for cname, bases in class_bases.items():
            for base in bases:
                before_b = len(per_class_loads[base])
                per_class_loads[base].update(per_class_loads[cname])
                if len(per_class_loads[base]) > before_b:
                    changed = True
                before_c = len(per_class_loads[cname])
                per_class_loads[cname].update(per_class_loads[base])
                if len(per_class_loads[cname]) > before_c:
                    changed = True

    all_evaluated_paths: list[str] = []
    active_evaluated_paths: list[str] = []
    active_computed_paths: list[str] = []
    all_strings: list[str] = []
    active_strings: list[str] = []
    broad_mub_traversed = False
    class_attr_values: dict[str, dict[str, str]] = {}
    class_attr_types: dict[str, dict[str, str]] = {}

    def _record_path(val: str, *, is_active: bool, is_computed: bool) -> None:
        all_evaluated_paths.append(val)
        if is_active:
            active_evaluated_paths.append(val)
            if is_computed:
                active_computed_paths.append(val)

    def _strip_trailing_glob_wildcards(path_str: str) -> str:
        parts = [seg for seg in path_str.replace("\\", "/").split("/") if seg]
        base_parts: list[str] = []
        for seg in parts:
            if any(ch in seg for ch in "*?["):
                break
            base_parts.append(seg)
        return "/".join(base_parts)

    def _check_broad_mub_call(
        call: ast.Call,
        env: Mapping[str, str],
        env_types: Mapping[str, str],
    ) -> None:
        nonlocal broad_mub_traversed
        func = call.func
        if isinstance(func, ast.Attribute) and func.attr in {"rglob", "glob", "iterdir", "walk"}:
            recv_val = _eval_ast_path_expr(
                func.value, env, var_types=env_types, class_attr_values=class_attr_values
            )
            if recv_val is not None and _is_broad_mub_dir_path(recv_val):
                broad_mub_traversed = True
        if (isinstance(func, ast.Attribute) and func.attr in {"walk", "scandir", "listdir"}) or (
            isinstance(func, ast.Name) and func.id in {"walk", "scandir", "listdir"}
        ):
            target_arg = (
                call.args[0]
                if call.args
                else next((kw.value for kw in call.keywords if kw.arg in {"top", "path"}), None)
            )
            if target_arg is not None:
                arg_val = _eval_ast_path_expr(
                    target_arg, env, var_types=env_types, class_attr_values=class_attr_values
                )
                if arg_val is not None and _is_broad_mub_dir_path(arg_val):
                    broad_mub_traversed = True
        if (isinstance(func, ast.Attribute) and func.attr in {"glob", "iglob"}) or (
            isinstance(func, ast.Name) and func.id in {"glob", "iglob"}
        ):
            glob_args: list[ast.AST] = []
            if call.args:
                glob_args.append(call.args[0])
            for kw in call.keywords:
                if kw.arg in {"pathname", "root_dir"}:
                    glob_args.append(kw.value)
            for glob_arg in glob_args:
                arg_val = _eval_ast_path_expr(
                    glob_arg, env, var_types=env_types, class_attr_values=class_attr_values
                )
                if arg_val is not None:
                    base_val = _strip_trailing_glob_wildcards(arg_val)
                    if base_val and _is_broad_mub_dir_path(base_val):
                        broad_mub_traversed = True

    def _expand_comp_generators(
        generators: Sequence[ast.comprehension],
        idx: int,
        elt: ast.AST,
        env: Mapping[str, str],
        seq_env: Mapping[str, list[tuple[Any, Any]]],
        env_types: Mapping[str, str],
        computed_vars: frozenset[str],
        *,
        is_active: bool,
        in_computed_ctx: bool,
    ) -> None:
        if idx >= len(generators):
            _collect_expr_paths(
                elt,
                env,
                seq_env,
                env_types=env_types,
                computed_vars=computed_vars,
                is_active=is_active,
                in_computed_ctx=in_computed_ctx,
            )
            return
        gen = generators[idx]
        items = _eval_const_iterable_items(
            gen.iter,
            env,
            seq_env,
            computed_vars,
            var_types=env_types,
            class_attr_values=class_attr_values,
        )
        if items:
            all_bound = True
            for item_val, item_comp in items:
                sub_env = dict(env)
                sub_comp = set(computed_vars)
                if _bind_loop_target(gen.target, item_val, item_comp, sub_env, sub_comp):
                    sub_frozen = frozenset(sub_comp)
                    for cond in gen.ifs:
                        _collect_expr_paths(
                            cond,
                            sub_env,
                            seq_env,
                            env_types=env_types,
                            computed_vars=sub_frozen,
                            is_active=is_active,
                        )
                    _expand_comp_generators(
                        generators,
                        idx + 1,
                        elt,
                        sub_env,
                        seq_env,
                        env_types,
                        sub_frozen,
                        is_active=is_active,
                        in_computed_ctx=in_computed_ctx,
                    )
                else:
                    all_bound = False
                    break
            if all_bound:
                return
        _collect_expr_paths(
            gen.iter,
            env,
            seq_env,
            env_types=env_types,
            computed_vars=computed_vars,
            is_active=is_active,
            in_computed_ctx=in_computed_ctx,
        )
        for cond in gen.ifs:
            _collect_expr_paths(
                cond,
                env,
                seq_env,
                env_types=env_types,
                computed_vars=computed_vars,
                is_active=is_active,
            )
        _expand_comp_generators(
            generators,
            idx + 1,
            elt,
            env,
            seq_env,
            env_types,
            computed_vars,
            is_active=is_active,
            in_computed_ctx=in_computed_ctx,
        )

    def _collect_expr_paths(
        expr: ast.AST,
        env: Mapping[str, str],
        seq_env: Mapping[str, list[tuple[Any, Any]]],
        *,
        env_types: Mapping[str, str] | None = None,
        computed_vars: frozenset[str] = frozenset(),
        is_active: bool,
        in_computed_ctx: bool = False,
    ) -> None:
        cur_env_types: Mapping[str, str] = {} if env_types is None else env_types
        if isinstance(expr, ast.Call):
            _check_broad_mub_call(expr, env, cur_env_types)
        if isinstance(expr, (ast.ListComp, ast.SetComp, ast.GeneratorExp)) and expr.generators:
            _expand_comp_generators(
                expr.generators,
                0,
                expr.elt,
                env,
                seq_env,
                cur_env_types,
                computed_vars,
                is_active=is_active,
                in_computed_ctx=in_computed_ctx,
            )
            return

        val = _eval_ast_path_expr(
            expr, env, var_types=cur_env_types, class_attr_values=class_attr_values
        )
        if (
            isinstance(expr, ast.BinOp)
            and isinstance(expr.op, ast.Add)
            and val is not None
            and ("/" in val or "\\" in val)
        ):
            val = _norm_eval_path(val)
        is_comp = (
            in_computed_ctx
            or _is_computed_path_expr(expr)
            or (isinstance(expr, ast.Name) and expr.id in computed_vars)
        )
        if val is not None and not (isinstance(expr, ast.Constant) and id(expr) in doc_ids):
            _record_path(val, is_active=is_active, is_computed=is_comp)
        if isinstance(expr, ast.Constant) and isinstance(expr.value, str):
            if id(expr) not in doc_ids:
                all_strings.append(expr.value)
                if is_active:
                    active_strings.append(expr.value)
            return
        if isinstance(expr, ast.JoinedStr):
            if val is not None:
                all_strings.append(val)
                if is_active:
                    active_strings.append(val)
            return
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Add) and val is not None:
            all_strings.append(val)
            if is_active:
                active_strings.append(val)
            for child in ast.walk(expr):
                if isinstance(child, ast.Call):
                    _check_broad_mub_call(child, env, cur_env_types)
            return
        if isinstance(expr, (ast.Tuple, ast.List, ast.Set)):
            for elt in expr.elts:
                _collect_expr_paths(
                    elt,
                    env,
                    seq_env,
                    env_types=cur_env_types,
                    computed_vars=computed_vars,
                    is_active=is_active,
                    in_computed_ctx=in_computed_ctx,
                )
            return
        if isinstance(expr, ast.Dict):
            for k in expr.keys:
                if k is not None:
                    _collect_expr_paths(
                        k,
                        env,
                        seq_env,
                        env_types=cur_env_types,
                        computed_vars=computed_vars,
                        is_active=is_active,
                    )
            for v in expr.values:
                _collect_expr_paths(
                    v,
                    env,
                    seq_env,
                    env_types=cur_env_types,
                    computed_vars=computed_vars,
                    is_active=is_active,
                )
            return
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Div) and val is not None:
            for child in ast.iter_child_nodes(expr):
                if isinstance(child, ast.Call):
                    _check_broad_mub_call(child, env, cur_env_types)
            return
        if isinstance(expr, ast.Call) and val is not None:
            return
        for child in ast.iter_child_nodes(expr):
            _collect_expr_paths(
                child,
                env,
                seq_env,
                env_types=cur_env_types,
                computed_vars=computed_vars,
                is_active=is_active,
            )

    def _is_name_active(
        name: str,
        *,
        in_fn: bool,
        fn_loads: frozenset[str],
        class_attr_loads: frozenset[str] | None,
    ) -> bool:
        if name.startswith(("_", "DEAD", "UNUSED")):
            return False
        if in_fn:
            return name in fn_loads
        if not has_functions:
            return True
        if class_attr_loads is not None:
            return name in referenced_names or name in class_attr_loads
        return name in referenced_names

    def _is_attr_active(
        attr: str,
        *,
        class_attr_loads: frozenset[str] | None,
    ) -> bool:
        if attr == "_" or attr.startswith(("_unused", "_dead", "DEAD", "UNUSED")):
            return False
        if not has_functions:
            return True
        if class_attr_loads is not None:
            return attr in class_attr_loads
        return attr in referenced_attr_names

    def _is_target_active(
        target: ast.AST,
        *,
        in_fn: bool,
        fn_loads: frozenset[str],
        class_attr_loads: frozenset[str] | None,
    ) -> bool:
        names = _extract_target_names(target)
        attrs = _extract_target_attrs(target)
        if not names and not attrs:
            return True
        return any(
            _is_name_active(
                n,
                in_fn=in_fn,
                fn_loads=fn_loads,
                class_attr_loads=class_attr_loads,
            )
            for n in names
        ) or any(
            _is_attr_active(a, class_attr_loads=class_attr_loads)
            for a in attrs
        )

    def _collect_assign_rhs(
        target: ast.AST,
        value: ast.AST,
        env: Mapping[str, str],
        seq_env: Mapping[str, list[tuple[Any, Any]]],
        *,
        env_types: Mapping[str, str] | None = None,
        computed_vars: frozenset[str],
        in_fn: bool,
        fn_loads: frozenset[str],
        class_attr_loads: frozenset[str] | None,
    ) -> None:
        cur_env_types: Mapping[str, str] = {} if env_types is None else env_types
        if isinstance(target, (ast.Tuple, ast.List)) and isinstance(value, (ast.Tuple, ast.List)):
            matched = _match_unpack_elements(target.elts, value.elts)
            if matched is not None:
                pairs, star_target, star_values = matched
                for t_elt, v_elt in pairs:
                    _collect_assign_rhs(
                        t_elt,
                        v_elt,
                        env,
                        seq_env,
                        env_types=cur_env_types,
                        computed_vars=computed_vars,
                        in_fn=in_fn,
                        fn_loads=fn_loads,
                        class_attr_loads=class_attr_loads,
                    )
                if star_target is not None:
                    star_active = _is_target_active(
                        star_target,
                        in_fn=in_fn,
                        fn_loads=fn_loads,
                        class_attr_loads=class_attr_loads,
                    )
                    for sv in star_values:
                        _collect_expr_paths(
                            sv,
                            env,
                            seq_env,
                            env_types=cur_env_types,
                            computed_vars=computed_vars,
                            is_active=star_active,
                        )
                return
        is_active = _is_target_active(
            target,
            in_fn=in_fn,
            fn_loads=fn_loads,
            class_attr_loads=class_attr_loads,
        )
        _collect_expr_paths(
            value, env, seq_env, env_types=cur_env_types, computed_vars=computed_vars, is_active=is_active
        )

    def _bind_class_attr_aliases(
        bound_pairs: Sequence[tuple[str, bool]],
        env: dict[str, str],
        class_name: str | None,
    ) -> None:
        if class_name is None:
            return
        for bname, _ in bound_pairs:
            if bname not in env:
                continue
            if "." not in bname:
                attr = bname
            elif bname.startswith(("self.", "cls.", f"{class_name}.")):
                attr = bname.split(".", 1)[1]
                if "." in attr:
                    continue
            else:
                continue
            bval = env[bname]
            env[f"self.{attr}"] = bval
            env[f"cls.{attr}"] = bval
            env[f"{class_name}.{attr}"] = bval

    def _bind_target_types(
        target: ast.AST,
        value: ast.AST | None,
        ann: ast.AST | None,
        env_types: dict[str, str],
        class_name: str | None,
    ) -> None:
        inferred = (
            _infer_assigned_class(value, ann)
            if value is not None
            else _infer_assigned_class(ast.Constant(None), ann)
        )
        if inferred is None and isinstance(value, ast.Name):
            inferred = env_types.get(value.id)
        elif inferred is None and isinstance(value, ast.Attribute):
            inferred = env_types.get(_ast_attr_chain(value))
        if inferred is None:
            return
        if isinstance(target, ast.Name):
            env_types[target.id] = inferred
            if class_name is not None:
                env_types[f"self.{target.id}"] = inferred
                env_types[f"cls.{target.id}"] = inferred
                env_types[f"{class_name}.{target.id}"] = inferred
        elif isinstance(target, ast.Attribute):
            chain = _ast_attr_chain(target)
            env_types[chain] = inferred
            if class_name is not None and chain.startswith(("self.", "cls.", f"{class_name}.")):
                attr = chain.split(".", 1)[1]
                if "." not in attr:
                    env_types[f"self.{attr}"] = inferred
                    env_types[f"cls.{attr}"] = inferred
                    env_types[f"{class_name}.{attr}"] = inferred

    def _is_classmethod(fn_node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
        return any(isinstance(dec, ast.Name) and dec.id == "classmethod" for dec in fn_node.decorator_list)

    def _topo_order_block_stmts(stmts: Sequence[ast.stmt]) -> list[ast.stmt]:
        has_cls = any(isinstance(s, ast.ClassDef) for s in stmts)
        has_fn = any(isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef)) for s in stmts)
        if not has_cls and not has_fn:
            return list(stmts)
        non_fn = [s for s in stmts if not isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef))]
        fns = [s for s in stmts if isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef))]
        cls_by_name = {s.name: s for s in non_fn if isinstance(s, ast.ClassDef)}
        if len(cls_by_name) <= 1:
            return non_fn + fns
        emitted: set[str] = set()
        visiting: set[str] = set()
        ordered_non_fn: list[ast.stmt] = []

        def _emit_class(cnode: ast.ClassDef) -> None:
            if cnode.name in emitted or cnode.name in visiting:
                return
            visiting.add(cnode.name)
            for bname in class_bases.get(cnode.name, ()):
                if bname in cls_by_name:
                    _emit_class(cls_by_name[bname])
            visiting.discard(cnode.name)
            if cnode.name not in emitted:
                emitted.add(cnode.name)
                ordered_non_fn.append(cnode)

        for s in non_fn:
            if isinstance(s, ast.ClassDef):
                _emit_class(s)
            else:
                ordered_non_fn.append(s)
        return ordered_non_fn + fns

    def _resolve_class_attrs(
        ordered_cls_body: Sequence[ast.stmt],
        fn_map: Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef],
        init_env: Mapping[str, str],
        init_types: Mapping[str, str],
        class_name: str,
    ) -> tuple[dict[str, str], dict[str, str], dict[str, str], set[str]]:
        cls_prefixes = ("self.", "cls.", f"{class_name}.")

        def _sync_cls_keys(src_env: Mapping[str, str], dst_env: dict[str, str]) -> None:
            for k, v in src_env.items():
                if k.startswith(cls_prefixes):
                    dst_env[k] = v

        def _run_stmts(
            stmts: Sequence[ast.stmt],
            cur_env: dict[str, str],
            cur_types: dict[str, str],
            *,
            allow_augassign: bool,
            aug_keys: set[str] | None = None,
            call_depth: int = 0,
        ) -> None:
            def _maybe_follow_helper_call(expr: ast.AST) -> None:
                if call_depth >= 4 or not isinstance(expr, ast.Call):
                    return
                func = expr.func
                if (
                    isinstance(func, ast.Attribute)
                    and isinstance(func.value, ast.Name)
                    and func.value.id in {"self", "cls"}
                    and func.attr in fn_map
                ):
                    target_fn = fn_map[func.attr]
                    h_env = dict(cur_env)
                    h_types = dict(cur_types)
                    f_args = [*target_fn.args.posonlyargs, *target_fn.args.args]
                    if f_args and f_args[0].arg in {"self", "cls"}:
                        f_args = f_args[1:]
                    for param, arg_expr in zip(f_args, expr.args, strict=False):
                        aval = _eval_ast_path_expr(
                            arg_expr, cur_env, var_types=cur_types, class_attr_values=class_attr_values
                        )
                        if aval is not None:
                            h_env[param.arg] = aval
                        inferred = _infer_assigned_class(arg_expr)
                        if inferred is not None:
                            h_types[param.arg] = inferred
                    for kw in expr.keywords:
                        if kw.arg:
                            aval = _eval_ast_path_expr(
                                kw.value, cur_env, var_types=cur_types, class_attr_values=class_attr_values
                            )
                            if aval is not None:
                                h_env[kw.arg] = aval
                    _run_stmts(
                        target_fn.body,
                        h_env,
                        h_types,
                        allow_augassign=allow_augassign,
                        aug_keys=aug_keys,
                        call_depth=call_depth + 1,
                    )
                    _sync_cls_keys(h_env, cur_env)
                    _sync_cls_keys(h_types, cur_types)

            for s in stmts:
                if isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    f_env = dict(cur_env)
                    f_types = dict(cur_types)
                    _run_stmts(
                        s.body,
                        f_env,
                        f_types,
                        allow_augassign=allow_augassign,
                        aug_keys=aug_keys,
                        call_depth=call_depth,
                    )
                    _sync_cls_keys(f_env, cur_env)
                    _sync_cls_keys(f_types, cur_types)
                elif isinstance(s, ast.Assign):
                    _maybe_follow_helper_call(s.value)
                    for tgt in s.targets:
                        bp = _bind_target_env(
                            tgt,
                            s.value,
                            cur_env,
                            var_types=cur_types,
                            class_attr_values=class_attr_values,
                        )
                        _bind_class_attr_aliases(bp, cur_env, class_name)
                        _bind_target_types(tgt, s.value, None, cur_types, class_name)
                elif isinstance(s, ast.AnnAssign) and s.value is not None:
                    _maybe_follow_helper_call(s.value)
                    bp = _bind_target_env(
                        s.target,
                        s.value,
                        cur_env,
                        var_types=cur_types,
                        class_attr_values=class_attr_values,
                    )
                    _bind_class_attr_aliases(bp, cur_env, class_name)
                    _bind_target_types(s.target, s.value, s.annotation, cur_types, class_name)
                elif isinstance(s, ast.AugAssign):
                    if (
                        allow_augassign
                        and isinstance(s.op, (ast.Div, ast.Add))
                        and isinstance(s.target, (ast.Name, ast.Attribute))
                    ):
                        load_t: ast.expr = (
                            ast.Name(id=s.target.id, ctx=ast.Load())
                            if isinstance(s.target, ast.Name)
                            else ast.Attribute(
                                value=s.target.value, attr=s.target.attr, ctx=ast.Load()
                            )
                        )
                        synth = ast.BinOp(left=load_t, op=s.op, right=s.value)
                        bp = _bind_target_env(
                            s.target,
                            synth,
                            cur_env,
                            var_types=cur_types,
                            class_attr_values=class_attr_values,
                        )
                        _bind_class_attr_aliases(bp, cur_env, class_name)
                        if aug_keys is not None:
                            for bname, _ in bp:
                                if bname.startswith(cls_prefixes):
                                    attr = bname.split(".", 1)[1]
                                    if "." not in attr:
                                        aug_keys.update({f"self.{attr}", f"cls.{attr}", f"{class_name}.{attr}"})
                elif isinstance(s, ast.Expr):
                    _maybe_follow_helper_call(s.value)
                elif isinstance(s, (ast.If, ast.While, ast.AsyncFor, ast.For)):
                    _run_stmts(
                        s.body,
                        cur_env,
                        cur_types,
                        allow_augassign=allow_augassign,
                        aug_keys=aug_keys,
                        call_depth=call_depth,
                    )
                    _run_stmts(
                        s.orelse,
                        cur_env,
                        cur_types,
                        allow_augassign=allow_augassign,
                        aug_keys=aug_keys,
                        call_depth=call_depth,
                    )
                elif isinstance(s, (ast.With, ast.AsyncWith)):
                    _run_stmts(
                        s.body,
                        cur_env,
                        cur_types,
                        allow_augassign=allow_augassign,
                        aug_keys=aug_keys,
                        call_depth=call_depth,
                    )
                elif isinstance(s, ast.Try):
                    _run_stmts(
                        s.body,
                        cur_env,
                        cur_types,
                        allow_augassign=allow_augassign,
                        aug_keys=aug_keys,
                        call_depth=call_depth,
                    )
                    for h in s.handlers:
                        _run_stmts(
                            h.body,
                            cur_env,
                            cur_types,
                            allow_augassign=allow_augassign,
                            aug_keys=aug_keys,
                            call_depth=call_depth,
                        )
                    _run_stmts(
                        s.orelse,
                        cur_env,
                        cur_types,
                        allow_augassign=allow_augassign,
                        aug_keys=aug_keys,
                        call_depth=call_depth,
                    )
                    _run_stmts(
                        s.finalbody,
                        cur_env,
                        cur_types,
                        allow_augassign=allow_augassign,
                        aug_keys=aug_keys,
                        call_depth=call_depth,
                    )

        base_seed = dict(init_env)
        base_types = dict(init_types)
        _run_stmts(ordered_cls_body, base_seed, base_types, allow_augassign=False)
        _run_stmts(ordered_cls_body, base_seed, base_types, allow_augassign=False)
        converged_env = dict(base_seed)
        converged_types = dict(base_types)
        aug_keys: set[str] = set()
        _run_stmts(
            ordered_cls_body,
            converged_env,
            converged_types,
            allow_augassign=True,
            aug_keys=aug_keys,
        )
        aug_snapshot = {k: converged_env[k] for k in aug_keys if k in converged_env}
        _run_stmts(ordered_cls_body, converged_env, converged_types, allow_augassign=False)
        converged_env.update(aug_snapshot)
        return base_seed, converged_env, converged_types, aug_keys

    def _walk_block(
        stmts: Sequence[ast.stmt],
        env: dict[str, str],
        seq_env: dict[str, list[tuple[Any, Any]]],
        *,
        env_types: dict[str, str] | None = None,
        computed_vars: frozenset[str] = frozenset(),
        in_fn: bool,
        fn_loads: frozenset[str] = frozenset(),
        class_name: str | None = None,
        class_attr_loads: frozenset[str] | None = None,
        aug_pending: dict[str, str] | None = None,
        aug_lock_keys: frozenset[str] = frozenset(),
    ) -> None:
        cur_types = {} if env_types is None else env_types
        ordered_stmts = stmts if class_name is not None else _topo_order_block_stmts(stmts)
        for stmt in ordered_stmts:
            if isinstance(stmt, ast.Assign):
                if len(stmt.targets) == 1:
                    _collect_assign_rhs(
                        stmt.targets[0],
                        stmt.value,
                        env,
                        seq_env,
                        env_types=cur_types,
                        computed_vars=computed_vars,
                        in_fn=in_fn,
                        fn_loads=fn_loads,
                        class_attr_loads=class_attr_loads,
                    )
                else:
                    is_active = any(
                        _is_target_active(
                            t,
                            in_fn=in_fn,
                            fn_loads=fn_loads,
                            class_attr_loads=class_attr_loads,
                        )
                        for t in stmt.targets
                    )
                    _collect_expr_paths(
                        stmt.value,
                        env,
                        seq_env,
                        env_types=cur_types,
                        computed_vars=computed_vars,
                        is_active=is_active,
                    )
                saved_locked = {k: env[k] for k in aug_lock_keys if k in env}
                for tgt in stmt.targets:
                    bound_pairs = _bind_target_env(
                        tgt,
                        stmt.value,
                        env,
                        var_types=cur_types,
                        class_attr_values=class_attr_values,
                    )
                    _bind_class_attr_aliases(bound_pairs, env, class_name)
                    _bind_target_types(tgt, stmt.value, None, cur_types, class_name)
                    if isinstance(tgt, ast.Name) and isinstance(stmt.value, (ast.Tuple, ast.List, ast.Set)):
                        seq_vals = _eval_const_iterable_items(
                            stmt.value,
                            env,
                            seq_env,
                            computed_vars,
                            var_types=cur_types,
                            class_attr_values=class_attr_values,
                        )
                        if seq_vals:
                            seq_env[tgt.id] = seq_vals
                if saved_locked:
                    env.update(saved_locked)
            elif isinstance(stmt, ast.AnnAssign):
                if stmt.value is not None:
                    _collect_assign_rhs(
                        stmt.target,
                        stmt.value,
                        env,
                        seq_env,
                        env_types=cur_types,
                        computed_vars=computed_vars,
                        in_fn=in_fn,
                        fn_loads=fn_loads,
                        class_attr_loads=class_attr_loads,
                    )
                    saved_locked = {k: env[k] for k in aug_lock_keys if k in env}
                    bound_pairs = _bind_target_env(
                        stmt.target,
                        stmt.value,
                        env,
                        var_types=cur_types,
                        class_attr_values=class_attr_values,
                    )
                    _bind_class_attr_aliases(bound_pairs, env, class_name)
                    if saved_locked:
                        env.update(saved_locked)
                _bind_target_types(stmt.target, stmt.value, stmt.annotation, cur_types, class_name)
            elif isinstance(stmt, ast.AugAssign):
                if isinstance(stmt.op, (ast.Div, ast.Add)) and isinstance(stmt.target, (ast.Name, ast.Attribute)):
                    if isinstance(stmt.target, ast.Name):
                        load_target: ast.expr = ast.Name(id=stmt.target.id, ctx=ast.Load())
                        t_key = stmt.target.id
                    else:
                        load_target = ast.Attribute(
                            value=stmt.target.value,
                            attr=stmt.target.attr,
                            ctx=ast.Load(),
                        )
                        t_key = _ast_attr_chain(stmt.target)
                    eval_env = dict(env)
                    if aug_pending is not None and t_key in aug_pending:
                        eval_env[t_key] = aug_pending.pop(t_key)
                    synth_value = ast.BinOp(left=load_target, op=stmt.op, right=stmt.value)
                    _collect_assign_rhs(
                        stmt.target,
                        synth_value,
                        eval_env,
                        seq_env,
                        env_types=cur_types,
                        computed_vars=computed_vars,
                        in_fn=in_fn,
                        fn_loads=fn_loads,
                        class_attr_loads=class_attr_loads,
                    )
                    bound_pairs = _bind_target_env(
                        stmt.target,
                        synth_value,
                        eval_env,
                        var_types=cur_types,
                        class_attr_values=class_attr_values,
                    )
                    env.update(eval_env)
                    _bind_class_attr_aliases(bound_pairs, env, class_name)
                    if aug_pending is not None and class_name is not None:
                        for bname, _ in bound_pairs:
                            if bname.startswith(("self.", "cls.", f"{class_name}.")):
                                attr = bname.split(".", 1)[1]
                                for pfx in ("self.", "cls.", f"{class_name}."):
                                    aug_pending.pop(f"{pfx}{attr}", None)
                    if (
                        isinstance(stmt.op, ast.Add)
                        and isinstance(stmt.target, ast.Name)
                        and isinstance(stmt.value, (ast.Tuple, ast.List, ast.Set))
                    ):
                        extra_seq = _eval_const_iterable_items(
                            stmt.value,
                            env,
                            seq_env,
                            computed_vars,
                            var_types=cur_types,
                            class_attr_values=class_attr_values,
                        )
                        if extra_seq:
                            seq_env[stmt.target.id] = [*seq_env.get(stmt.target.id, []), *extra_seq]
                else:
                    is_active = _is_target_active(
                        stmt.target,
                        in_fn=in_fn,
                        fn_loads=fn_loads,
                        class_attr_loads=class_attr_loads,
                    )
                    _collect_expr_paths(
                        stmt.value,
                        env,
                        seq_env,
                        env_types=cur_types,
                        computed_vars=computed_vars,
                        is_active=is_active,
                    )
            elif isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                local_loads = frozenset(
                    sub.id
                    for sub in ast.walk(stmt)
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load)
                )
                fn_env = dict(env)
                fn_types = dict(cur_types)
                all_args = [*stmt.args.posonlyargs, *stmt.args.args, *stmt.args.kwonlyargs]
                if stmt.args.vararg is not None:
                    all_args.append(stmt.args.vararg)
                if stmt.args.kwarg is not None:
                    all_args.append(stmt.args.kwarg)
                for arg in all_args:
                    if isinstance(arg.annotation, ast.Name) and arg.annotation.id in class_names:
                        fn_types[arg.arg] = arg.annotation.id
                _walk_block(
                    stmt.body,
                    fn_env,
                    dict(seq_env),
                    env_types=fn_types,
                    computed_vars=computed_vars,
                    in_fn=True,
                    fn_loads=local_loads,
                    class_name=None,
                    class_attr_loads=class_attr_loads,
                    aug_pending=aug_pending,
                    aug_lock_keys=aug_lock_keys,
                )
                if class_name is not None:
                    cls_prefixes = ("self.", "cls.", f"{class_name}.")
                    for key, val in fn_env.items():
                        if key.startswith(cls_prefixes) and key not in aug_lock_keys:
                            env[key] = val
            elif isinstance(stmt, ast.ClassDef):
                cls_loads = set(per_class_loads.get(stmt.name, set())) | untyped_external_loads
                cls_env = dict(env)
                cls_types = dict(cur_types)
                for base_name in class_bases.get(stmt.name, ()):
                    for attr_k, attr_v in class_attr_values.get(base_name, {}).items():
                        cls_env[f"self.{attr_k}"] = attr_v
                        cls_env[f"cls.{attr_k}"] = attr_v
                        cls_env[f"{stmt.name}.{attr_k}"] = attr_v
                    for attr_k, attr_t in class_attr_types.get(base_name, {}).items():
                        cls_types[f"self.{attr_k}"] = attr_t
                        cls_types[f"cls.{attr_k}"] = attr_t
                        cls_types[f"{stmt.name}.{attr_k}"] = attr_t

                non_fn_stmts = [
                    sub_stmt
                    for sub_stmt in stmt.body
                    if not isinstance(sub_stmt, (ast.FunctionDef, ast.AsyncFunctionDef))
                ]
                fn_stmts = [
                    sub_stmt
                    for sub_stmt in stmt.body
                    if isinstance(sub_stmt, (ast.FunctionDef, ast.AsyncFunctionDef))
                ]
                init_stmts = [s for s in fn_stmts if s.name == "__new__"] + [
                    s for s in fn_stmts if s.name == "__init__"
                ]
                cm_stmts = [
                    s
                    for s in fn_stmts
                    if s.name not in {"__new__", "__init__"} and _is_classmethod(s)
                ]
                other_fns = [
                    s
                    for s in fn_stmts
                    if s.name not in {"__new__", "__init__"} and not _is_classmethod(s)
                ]
                ordered_cls_body = non_fn_stmts + init_stmts + cm_stmts + other_fns
                fn_map = {s.name: s for s in fn_stmts}
                base_seed, converged_env, converged_types, aug_keys = _resolve_class_attrs(
                    ordered_cls_body, fn_map, cls_env, cls_types, stmt.name
                )
                cls_aug_pending = {k: base_seed[k] for k in aug_keys if k in base_seed}
                cls_env.update(converged_env)
                cls_types.update(converged_types)
                _walk_block(
                    ordered_cls_body,
                    cls_env,
                    dict(seq_env),
                    env_types=cls_types,
                    computed_vars=computed_vars,
                    in_fn=in_fn,
                    fn_loads=fn_loads,
                    class_name=stmt.name,
                    class_attr_loads=frozenset(cls_loads),
                    aug_pending=cls_aug_pending,
                    aug_lock_keys=frozenset(aug_keys),
                )
                prefix = f"{stmt.name}."
                exported_vals: dict[str, str] = {}
                exported_types: dict[str, str] = {}
                for key, val in cls_env.items():
                    if key.startswith(prefix):
                        attr_name = key[len(prefix) :]
                        exported_vals[attr_name] = val
                        env[key] = val
                for key, tval in cls_types.items():
                    if key.startswith(prefix):
                        attr_name = key[len(prefix) :]
                        exported_types[attr_name] = tval
                        cur_types[key] = tval
                class_attr_values[stmt.name] = exported_vals
                class_attr_types[stmt.name] = exported_types
            elif isinstance(stmt, ast.For):
                _collect_expr_paths(
                    stmt.iter,
                    env,
                    seq_env,
                    env_types=cur_types,
                    computed_vars=computed_vars,
                    is_active=(in_fn or not has_functions),
                )
                items = _eval_const_iterable_items(
                    stmt.iter,
                    env,
                    seq_env,
                    computed_vars,
                    var_types=cur_types,
                    class_attr_values=class_attr_values,
                )
                if items:
                    for item_val, item_comp in items:
                        loop_env = dict(env)
                        loop_comp = set(computed_vars)
                        if _bind_loop_target(stmt.target, item_val, item_comp, loop_env, loop_comp):
                            _walk_block(
                                stmt.body,
                                loop_env,
                                seq_env,
                                env_types=dict(cur_types),
                                computed_vars=frozenset(loop_comp),
                                in_fn=in_fn,
                                fn_loads=fn_loads,
                                class_name=class_name,
                                class_attr_loads=class_attr_loads,
                                aug_pending=aug_pending,
                                aug_lock_keys=aug_lock_keys,
                            )
                        else:
                            _walk_block(
                                stmt.body,
                                env,
                                seq_env,
                                env_types=cur_types,
                                computed_vars=computed_vars,
                                in_fn=in_fn,
                                fn_loads=fn_loads,
                                class_name=class_name,
                                class_attr_loads=class_attr_loads,
                                aug_pending=aug_pending,
                                aug_lock_keys=aug_lock_keys,
                            )
                            break
                else:
                    _walk_block(
                        stmt.body,
                        env,
                        seq_env,
                        env_types=cur_types,
                        computed_vars=computed_vars,
                        in_fn=in_fn,
                        fn_loads=fn_loads,
                        class_name=class_name,
                        class_attr_loads=class_attr_loads,
                        aug_pending=aug_pending,
                        aug_lock_keys=aug_lock_keys,
                    )
                _walk_block(
                    stmt.orelse,
                    env,
                    seq_env,
                    env_types=cur_types,
                    computed_vars=computed_vars,
                    in_fn=in_fn,
                    fn_loads=fn_loads,
                    class_name=class_name,
                    class_attr_loads=class_attr_loads,
                    aug_pending=aug_pending,
                    aug_lock_keys=aug_lock_keys,
                )
            elif isinstance(stmt, (ast.If, ast.While, ast.AsyncFor)):
                for child_expr in (getattr(stmt, "test", None), getattr(stmt, "iter", None)):
                    if child_expr is not None:
                        _collect_expr_paths(
                            child_expr,
                            env,
                            seq_env,
                            env_types=cur_types,
                            computed_vars=computed_vars,
                            is_active=(in_fn or not has_functions),
                        )
                _walk_block(
                    stmt.body,
                    env,
                    seq_env,
                    env_types=cur_types,
                    computed_vars=computed_vars,
                    in_fn=in_fn,
                    fn_loads=fn_loads,
                    class_name=class_name,
                    class_attr_loads=class_attr_loads,
                    aug_pending=aug_pending,
                    aug_lock_keys=aug_lock_keys,
                )
                _walk_block(
                    stmt.orelse,
                    env,
                    seq_env,
                    env_types=cur_types,
                    computed_vars=computed_vars,
                    in_fn=in_fn,
                    fn_loads=fn_loads,
                    class_name=class_name,
                    class_attr_loads=class_attr_loads,
                    aug_pending=aug_pending,
                    aug_lock_keys=aug_lock_keys,
                )
            elif isinstance(stmt, (ast.With, ast.AsyncWith)):
                for item in stmt.items:
                    _collect_expr_paths(
                        item.context_expr,
                        env,
                        seq_env,
                        env_types=cur_types,
                        computed_vars=computed_vars,
                        is_active=(in_fn or not has_functions),
                    )
                _walk_block(
                    stmt.body,
                    env,
                    seq_env,
                    env_types=cur_types,
                    computed_vars=computed_vars,
                    in_fn=in_fn,
                    fn_loads=fn_loads,
                    class_name=class_name,
                    class_attr_loads=class_attr_loads,
                    aug_pending=aug_pending,
                    aug_lock_keys=aug_lock_keys,
                )
            elif isinstance(stmt, ast.Try):
                _walk_block(
                    stmt.body,
                    env,
                    seq_env,
                    env_types=cur_types,
                    computed_vars=computed_vars,
                    in_fn=in_fn,
                    fn_loads=fn_loads,
                    class_name=class_name,
                    class_attr_loads=class_attr_loads,
                    aug_pending=aug_pending,
                    aug_lock_keys=aug_lock_keys,
                )
                for h in stmt.handlers:
                    _walk_block(
                        h.body,
                        env,
                        seq_env,
                        env_types=cur_types,
                        computed_vars=computed_vars,
                        in_fn=in_fn,
                        fn_loads=fn_loads,
                        class_name=class_name,
                        class_attr_loads=class_attr_loads,
                        aug_pending=aug_pending,
                        aug_lock_keys=aug_lock_keys,
                    )
                _walk_block(
                    stmt.orelse,
                    env,
                    seq_env,
                    env_types=cur_types,
                    computed_vars=computed_vars,
                    in_fn=in_fn,
                    fn_loads=fn_loads,
                    class_name=class_name,
                    class_attr_loads=class_attr_loads,
                    aug_pending=aug_pending,
                    aug_lock_keys=aug_lock_keys,
                )
                _walk_block(
                    stmt.finalbody,
                    env,
                    seq_env,
                    env_types=cur_types,
                    computed_vars=computed_vars,
                    in_fn=in_fn,
                    fn_loads=fn_loads,
                    class_name=class_name,
                    class_attr_loads=class_attr_loads,
                    aug_pending=aug_pending,
                    aug_lock_keys=aug_lock_keys,
                )
            else:
                for child in ast.iter_child_nodes(stmt):
                    if isinstance(child, ast.expr):
                        _collect_expr_paths(
                            child,
                            env,
                            seq_env,
                            env_types=cur_types,
                            computed_vars=computed_vars,
                            is_active=(in_fn or not has_functions),
                        )

    _walk_block(tree.body, {}, {}, in_fn=False)
    return _AstConsumerFacts(
        all_paths=tuple(all_evaluated_paths),
        active_paths=tuple(active_evaluated_paths),
        active_computed_paths=tuple(active_computed_paths),
        all_strings=tuple(all_strings),
        active_strings=tuple(active_strings),
        broad_mub_traversed=broad_mub_traversed,
        has_functions=has_functions,
    )


def _collect_ast_paths_and_active_strings(
    text: str,
) -> tuple[list[str], list[str], list[str], bool]:
    """Evaluate path expressions, active values, and docstring-filtered strings from Python source."""
    facts = _collect_ast_consumer_facts(text)
    return (
        list(facts.all_paths),
        list(facts.active_paths),
        list(facts.active_strings),
        facts.has_functions,
    )


def _check_rust_gate_adapter_consumer(repo_root: Path) -> ConsumerCheckResult:
    rel = "apps/codex_reader/chat_api/infrastructure/rust_gate_adapter.py"
    path = repo_root / rel
    if not path.is_file():
        return ConsumerCheckResult(rel, False, (f"Missing {rel}",), {})
    text = _read_utf8_no_bom(path)
    errors: list[str] = []
    try:
        facts = _collect_ast_consumer_facts(text)
    except SyntaxError as exc:
        return ConsumerCheckResult(rel, False, (f"{rel}: syntax error: {exc}",), {})

    for ep in facts.all_paths:
        segs = [s for s in ep.replace("\\", "/").split("/") if s]
        if "src" in segs:
            errors.append(f"{rel}: evaluated path contains stale 'src' segment: {ep!r}")
        if ep.endswith("Cargo.toml"):
            idx = ep.find("code/rust/")
            cand_rel = ep[idx:] if idx != -1 else (ep if ep.startswith("code/rust/") else "")
            if cand_rel and not (repo_root / cand_rel).is_file():
                errors.append(f"{rel}: referenced manifest does not exist: {cand_rel}")

    has_manifest_ref = any(
        ep == "code/rust/Cargo.toml" or ep.endswith("/code/rust/Cargo.toml")
        for ep in facts.active_paths
    )
    if not has_manifest_ref:
        errors.append(f"{rel}: missing active reference to code/rust/Cargo.toml")
    if "checks_g03" not in facts.active_strings:
        errors.append(f"{rel}: missing active crate reference 'checks_g03'")
    if "dag_v2_gate" not in facts.active_strings:
        errors.append(f"{rel}: missing active binary reference 'dag_v2_gate'")

    if not (repo_root / "code/rust/Cargo.toml").is_file():
        errors.append("Missing code/rust/Cargo.toml expected by rust_gate_adapter.py")
    g03_mf = repo_root / "code/rust/checks/checks_g03/Cargo.toml"
    if not g03_mf.is_file():
        errors.append("Missing code/rust/checks/checks_g03/Cargo.toml expected by rust_gate_adapter.py")
    else:
        g03 = load_toml_strict(g03_mf)
        bins = g03.get("bin", [])
        has_gate_bin = any(isinstance(b, dict) and b.get("name") == "dag_v2_gate" for b in bins)
        if not has_gate_bin:
            errors.append("checks_g03/Cargo.toml missing [[bin]] name = 'dag_v2_gate'")
    return ConsumerCheckResult(rel, len(errors) == 0, tuple(errors), {})


def _check_git_dag_projection_consumer(repo_root: Path) -> ConsumerCheckResult:
    proj_rel = "apps/codex_search/atlas/infrastructure/git_dag_projection.py"
    rec_rel = "code/rust/checks/checks_g07/gated_execution.rs"
    proj_path = repo_root / proj_rel
    rec_path = repo_root / rec_rel
    errors: list[str] = []
    if not proj_path.is_file():
        errors.append(f"Missing {proj_rel}")
    else:
        proj_text = _read_utf8_no_bom(proj_path)
        try:
            proj_facts = _collect_ast_consumer_facts(proj_text)
        except SyntaxError as exc:
            errors.append(f"{proj_rel}: syntax error: {exc}")
        else:
            for item in (*proj_facts.all_paths, *proj_facts.all_strings):
                norm_item = item.replace("\\", "/")
                if "code/rust/src" in norm_item or "src/checks" in norm_item:
                    errors.append(f"{proj_rel}: contains stale pre-migration path {item!r}")
            has_recorder_ref = any(
                rec_rel == ep or ep.endswith("/" + rec_rel)
                for ep in (*proj_facts.active_paths, *proj_facts.active_strings)
            )
            if not has_recorder_ref:
                errors.append(f"{proj_rel}: missing active reference to {rec_rel}")
            joined_active = "\n".join(proj_facts.active_strings)
            for req_tok in ("current_f2_manifest", "f2_replay_sources", "bound_files"):
                if req_tok not in joined_active:
                    errors.append(f"{proj_rel}: missing expected projection binding pattern {req_tok!r}")

    if not rec_path.is_file():
        errors.append(f"Missing {rec_rel}")
        return ConsumerCheckResult(proj_rel, False, tuple(errors), {})

    source = _read_utf8_no_bom(rec_path)
    manifest_fn = re.search(
        r"fn current_f2_manifest\([^)]*\)\s*->\s*Option<String>\s*\{(.*?)\n\}",
        source,
        re.DOTALL,
    )
    if manifest_fn is None:
        errors.append(f"{rec_rel}: failed regex match for fn current_f2_manifest")
    else:
        decl = manifest_fn.group(1)
        decl_match = re.fullmatch(
            r'\s*let\s+(family|\(edition,\s*family\))\s*=\s*match\s+check\s*\{(.*?)'
            r'_\s*=>\s*return None,\s*\};\s*Some\(format!\("([^"\\]+)"\)\)\s*',
            decl,
            re.DOTALL,
        )
        if decl_match is None:
            errors.append(f"{rec_rel}: current_f2_manifest body does not match git_dag_projection regex")
        else:
            binding, arms, template = decl_match.groups()
            versioned = binding != "family"
            path_format = r"dag/v2/receipts/f2_replay_sources/(?:v(?:[0-9]+|\{edition\})/)?\{family\}\.json"
            if not re.fullmatch(path_format, template) or versioned != ("{edition}" in template):
                errors.append(f"{rec_rel}: unsupported F2 manifest path template {template!r}")
            else:
                family_pat = r'"(?P<family>[a-z0-9_]+)"'
                val_pat = r'\(\s*(?P<edition>[0-9]+),\s*' + family_pat + r'\s*\)' if versioned else family_pat
                arm_re = re.compile(r'\s*"(?P<check>[^"\\]+)"\s*=>\s*' + val_pat + r',\s*')
                seen_checks: set[str] = set()
                arms_stripped = arms.strip()
                pos = 0
                while pos < len(arms_stripped):
                    row = arm_re.match(arms_stripped, pos)
                    if row is None or row["check"] in seen_checks:
                        errors.append(f"{rec_rel}: unsupported or repeated F2 manifest match arm")
                        break
                    seen_checks.add(row["check"])
                    pos = row.end()
                if not seen_checks and not errors:
                    errors.append(f"{rec_rel}: current_f2_manifest declares zero F2 match arms")

    bound_m = re.search(r"pub fn bound_files\(.*?(?=pub fn expected_command)", source, re.DOTALL)
    bound_paths: list[str] = []
    if bound_m is None:
        errors.append(f"{rec_rel}: failed regex match between bound_files and expected_command")
    else:
        wiring = re.findall(r"for file in\s*\[(.*?)\]\s*\{", bound_m.group(0), re.DOTALL)
        if len(wiring) != 1:
            errors.append(f"{rec_rel}: expected 1 `for file in [...]` block, got {len(wiring)}")
        else:
            bound_paths = re.findall(r'"([^"\\]+)"', wiring[0])
            if len(bound_paths) != 11:
                errors.append(f"{rec_rel}: expected 11 bound_files paths, got {len(bound_paths)}")
            if "code/rust/Cargo.lock" not in bound_paths:
                errors.append(f"{rec_rel}: code/rust/Cargo.lock missing from bound_files")
            if rec_rel not in bound_paths:
                errors.append(f"{rec_rel}: gated_execution.rs does not bind itself")
            for bpath in bound_paths:
                if not (repo_root / bpath).is_file():
                    errors.append(f"{rec_rel}: bound file missing on disk: {bpath}")

    return ConsumerCheckResult(
        proj_rel,
        len(errors) == 0,
        tuple(errors),
        {"bound_files_count": len(bound_paths)},
    )


def _check_zed_witnessed_pairs_consumer(repo_root: Path) -> ConsumerCheckResult:
    zed_rel = (
        "atlas/papers/007_computation_and_information/"
        "000_from_u0_to_computation/sat_solver/zed_witnessed_pairs/Cargo.toml"
    )
    zed_mf = repo_root / zed_rel
    if not zed_mf.is_file():
        return ConsumerCheckResult("zed_witnessed_pairs", False, (f"Missing {zed_rel}",), {})
    expected_zed_dir = (repo_root / "code/rust/compute/solvers/zed").resolve()
    expected_solvers_mf = (repo_root / "code/rust/compute/solvers/Cargo.toml").resolve()
    errors: list[str] = []
    data = load_toml_strict(zed_mf)
    pkg = data.get("package", {})
    ws_rel = pkg.get("workspace") if isinstance(pkg, dict) else None
    if not isinstance(ws_rel, str):
        errors.append(f"{zed_rel}: missing package.workspace")
        return ConsumerCheckResult("zed_witnessed_pairs", False, tuple(errors), {})

    ws_dir = (zed_mf.parent / ws_rel).resolve()
    if ws_dir != expected_zed_dir:
        errors.append(
            f"{zed_rel}: package.workspace resolves to {_safe_rel(ws_dir, repo_root)!r}, "
            "expected 'code/rust/compute/solvers/zed'"
        )
    ws_mf = ws_dir / "Cargo.toml"
    if not ws_mf.is_file():
        errors.append(f"{zed_rel}: workspace target missing Cargo.toml: {ws_rel}")
        return ConsumerCheckResult("zed_witnessed_pairs", False, tuple(errors), {})

    ws_data = load_toml_strict(ws_mf)
    ws_tbl = ws_data.get("workspace", {})
    members = ws_tbl.get("members", []) if isinstance(ws_tbl, dict) else []
    resolved_members = {(ws_dir / str(m)).resolve() for m in members}
    if zed_mf.parent.resolve() not in resolved_members:
        errors.append(f"{ws_mf}: [workspace].members does not resolve back to zed_witnessed_pairs")

    ws_deps = ws_tbl.get("dependencies", {}) if isinstance(ws_tbl, dict) else {}
    solvers_dep = ws_deps.get("engine_solvers", {}) if isinstance(ws_deps, dict) else {}
    ws_solvers_ok = False
    if isinstance(solvers_dep, dict) and isinstance(solvers_dep.get("path"), str):
        solvers_mf = (ws_dir / solvers_dep["path"] / "Cargo.toml").resolve()
        if not solvers_mf.is_file():
            errors.append(f"{ws_mf}: engine_solvers path missing Cargo.toml: {solvers_dep['path']}")
        elif solvers_mf != expected_solvers_mf:
            errors.append(
                f"{ws_mf}: [workspace.dependencies].engine_solvers resolves to "
                f"{_safe_rel(solvers_mf, repo_root)!r}, expected 'code/rust/compute/solvers/Cargo.toml'"
            )
        else:
            solvers_doc = load_toml_strict(solvers_mf)
            solvers_pkg = solvers_doc.get("package", {})
            solvers_name = solvers_pkg.get("name") if isinstance(solvers_pkg, dict) else None
            if solvers_name != "engine_solvers":
                errors.append(
                    f"{ws_mf}: [workspace.dependencies].engine_solvers resolves to {solvers_name!r}, "
                    "expected 'engine_solvers'"
                )
            else:
                ws_solvers_ok = True
    else:
        errors.append(f"{ws_mf}: missing [workspace.dependencies].engine_solvers path")

    deps = data.get("dependencies", {})
    if not isinstance(deps, dict):
        errors.append(f"{zed_rel}: missing [dependencies] table")
    else:
        zed_dep = deps.get("omega_zed_solver")
        if not isinstance(zed_dep, dict) or not isinstance(zed_dep.get("path"), str):
            errors.append(f"{zed_rel}: missing [dependencies].omega_zed_solver.path")
        else:
            zed_dep_dir = (zed_mf.parent / zed_dep["path"]).resolve()
            zed_dep_mf = zed_dep_dir / "Cargo.toml"
            if not zed_dep_mf.is_file():
                errors.append(f"{zed_rel}: omega_zed_solver path missing Cargo.toml: {zed_dep['path']}")
            elif zed_dep_dir != ws_dir or zed_dep_dir != expected_zed_dir:
                errors.append(
                    f"{zed_rel}: omega_zed_solver path {zed_dep['path']!r} must resolve to "
                    "code/rust/compute/solvers/zed"
                )
            else:
                zed_doc = load_toml_strict(zed_dep_mf)
                zed_pkg = zed_doc.get("package", {})
                zed_name = zed_pkg.get("name") if isinstance(zed_pkg, dict) else None
                if zed_name != "omega_zed_solver":
                    errors.append(
                        f"{zed_rel}: omega_zed_solver resolves to {zed_name!r}, expected 'omega_zed_solver'"
                    )

        es_dep = deps.get("engine_solvers")
        if es_dep is None:
            errors.append(f"{zed_rel}: missing required [dependencies].engine_solvers")
        elif isinstance(es_dep, dict) and es_dep.get("workspace") is True:
            if not ws_solvers_ok:
                errors.append(f"{zed_rel}: engine_solvers.workspace = true cannot resolve engine_solvers")
        elif isinstance(es_dep, dict) and isinstance(es_dep.get("path"), str):
            es_mf = (zed_mf.parent / es_dep["path"] / "Cargo.toml").resolve()
            if not es_mf.is_file():
                errors.append(f"{zed_rel}: engine_solvers path missing Cargo.toml: {es_dep['path']}")
            elif es_mf != expected_solvers_mf:
                errors.append(
                    f"{zed_rel}: [dependencies].engine_solvers resolves to "
                    f"{_safe_rel(es_mf, repo_root)!r}, expected 'code/rust/compute/solvers/Cargo.toml'"
                )
            else:
                es_doc = load_toml_strict(es_mf)
                es_pkg = es_doc.get("package", {})
                es_name = es_pkg.get("name") if isinstance(es_pkg, dict) else None
                if es_name != "engine_solvers":
                    errors.append(
                        f"{zed_rel}: [dependencies].engine_solvers resolves to {es_name!r}, "
                        "expected 'engine_solvers'"
                    )
        else:
            errors.append(f"{zed_rel}: [dependencies].engine_solvers must declare workspace = true or valid path")

    return ConsumerCheckResult(
        "zed_witnessed_pairs",
        len(errors) == 0,
        tuple(errors),
        {"workspace_dir": _safe_rel(ws_dir, repo_root)},
    )


def _check_dual_home_parity_consumer(repo_root: Path) -> ConsumerCheckResult:
    rel = "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py"
    path = repo_root / rel
    if not path.is_file():
        return ConsumerCheckResult(rel, False, (f"Missing {rel}",), {})
    errors: list[str] = []
    text = _read_utf8_no_bom(path)
    try:
        facts = _collect_ast_consumer_facts(text)
    except SyntaxError as exc:
        return ConsumerCheckResult(rel, False, (f"{rel}: syntax error: {exc}",), {})

    def _has_subcrate_path(raw_path: str, subcrate_rel: str) -> bool:
        norm = _norm_eval_path(raw_path).strip("/")
        return (
            norm == subcrate_rel
            or norm.startswith(subcrate_rel + "/")
            or norm.endswith("/" + subcrate_rel)
            or f"/{subcrate_rel}/" in norm
        )

    mub_dir = repo_root / "code/rust/math/mub"
    has_split_crates = (mub_dir / "systems").is_dir() or (mub_dir / "runtime_bridge").is_dir()
    has_math_sub = any(
        _has_subcrate_path(p, "code/rust/math/mub/math")
        for p in facts.active_computed_paths
    )
    has_n6_sub = any(
        _has_subcrate_path(p, "code/rust/math/mub/n6_cover")
        for p in facts.active_computed_paths
    )
    if facts.broad_mub_traversed:
        errors.append(
            f"{rel}: directly traverses broad code/rust/math/mub directory instead of math/ and n6_cover/"
        )
    if has_split_crates and not (has_math_sub and has_n6_sub):
        errors.append(
            f"{rel}: sweeps entire code/rust/math/mub without scoping to math/ and n6_cover/"
        )
    readme = mub_dir / "README.md"
    if readme.is_file():
        r_text = _read_utf8_no_bom(readme)
        if "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/rust/mub_n6_cover" in r_text:
            errors.append("code/rust/math/mub/README.md contains broken link to code/rust/mub_n6_cover")
    return ConsumerCheckResult(rel, len(errors) == 0, tuple(errors), {})


def _check_e2e_campaign_consumer(repo_root: Path) -> ConsumerCheckResult:
    rel = "code/rust/tests/e2e_campaign"
    camp_dir = repo_root / rel
    mf = camp_dir / "Cargo.toml"
    if not mf.is_file():
        return ConsumerCheckResult(rel, False, (f"Missing {rel}/Cargo.toml",), {})
    errors: list[str] = []
    data = load_toml_strict(mf)
    for section in ("dependencies", "dev-dependencies"):
        deps = data.get(section, {})
        if isinstance(deps, dict):
            for name, spec in sorted(deps.items()):
                if isinstance(spec, dict) and isinstance(spec.get("path"), str):
                    target = (camp_dir / spec["path"] / "Cargo.toml").resolve()
                    if not target.is_file():
                        errors.append(f"{rel}/Cargo.toml: missing path dep {name} -> {spec['path']}")
    for py_name in ("runner.py", "test_tier1_tier2.py"):
        py_path = camp_dir / py_name
        if py_path.is_file():
            py_txt = _read_utf8_no_bom(py_path)
            for req_json in ("migration_plan.json", "stub_specs.json", "missing_candidates.json"):
                if req_json in py_txt and not (repo_root / "code/rust" / req_json).is_file():
                    errors.append(f"{rel}/{py_name}: references absent code/rust/{req_json}")
    return ConsumerCheckResult(rel, len(errors) == 0, tuple(errors), {})


def _check_checks_g03_g07_consumer(repo_root: Path) -> ConsumerCheckResult:
    g03_rel = "code/rust/checks/checks_g03/validate.rs"
    g07_rel = "code/rust/checks/checks_g07/select_checks.rs"
    errors: list[str] = []
    if not (repo_root / g03_rel).is_file():
        errors.append(f"Missing {g03_rel}")
    else:
        g03_txt = _read_utf8_no_bom(repo_root / g03_rel)
        cw_m = re.search(r'CW_CRATE_TESTS\s*:\s*&str\s*=\s*"([^"]+)"', g03_txt)
        if cw_m is not None and not (repo_root / cw_m.group(1)).is_dir():
            errors.append(f"{g03_rel}: CW_CRATE_TESTS directory missing: {cw_m.group(1)}")
        lggr_m = re.search(r'LGGR_CRATE_TESTS\s*:\s*&str\s*=\s*"([^"]+)"', g03_txt)
        if lggr_m is not None and not (repo_root / lggr_m.group(1)).is_dir():
            errors.append(f"{g03_rel}: LGGR_CRATE_TESTS directory missing: {lggr_m.group(1)}")

    if not (repo_root / g07_rel).is_file():
        errors.append(f"Missing {g07_rel}")
    else:
        g07_txt = _read_utf8_no_bom(repo_root / g07_rel)
        dir_m = re.search(r'CHECK_CRATES_DIR\s*:\s*&str\s*=\s*"([^"]+)"', g07_txt)
        if dir_m is not None and not (repo_root / dir_m.group(1)).is_dir():
            errors.append(f"{g07_rel}: CHECK_CRATES_DIR missing: {dir_m.group(1)}")

    return ConsumerCheckResult("checks_g03_and_checks_g07", len(errors) == 0, tuple(errors), {})


def verify_consumer_paths(repo_root: Path) -> list[ConsumerCheckResult]:
    """Validate path, regex, and manifest invariants across all 9 coupled consumers."""
    return [
        _check_gates_toml_consumer(repo_root),
        _check_reviewed_language_pairs_consumer(repo_root),
        _check_mub_ownership_consumer(repo_root),
        _check_rust_gate_adapter_consumer(repo_root),
        _check_git_dag_projection_consumer(repo_root),
        _check_zed_witnessed_pairs_consumer(repo_root),
        _check_dual_home_parity_consumer(repo_root),
        _check_e2e_campaign_consumer(repo_root),
        _check_checks_g03_g07_consumer(repo_root),
    ]


def _collect_manifest_target_files(
    root: Path,
    target_rel: str,
    exclude_dirs: Sequence[str],
) -> list[Path]:
    exclude_set = set(exclude_dirs)
    norm = target_rel.rstrip("/")
    files: list[Path] = []

    if norm == "dag/derivations/**/lean_receipts":
        base = root / "dag/derivations"
        if not base.is_dir():
            return []
        for dp, dn, fn in os.walk(base):
            dn[:] = sorted(d for d in dn if d not in exclude_set)
            dp_path = Path(dp)
            if "lean_receipts" in dp_path.relative_to(base).parts:
                for name in fn:
                    files.append(dp_path / name)
        return sorted(files)

    if norm == "atlas/papers/000..006":
        papers_dir = root / "atlas/papers"
        if not papers_dir.is_dir():
            return []
        for sub in sorted(papers_dir.iterdir()):
            if sub.is_dir() and sub.name[:3] in {f"{i:03d}" for i in range(7)}:
                for dp, dn, fn in os.walk(sub):
                    dn[:] = sorted(d for d in dn if d not in exclude_set)
                    dp_path = Path(dp)
                    for name in fn:
                        files.append(dp_path / name)
        return sorted(files)

    if "*" in norm:
        return sorted(p for p in root.glob(norm) if p.is_file())

    target_path = root / norm
    if target_path.is_file():
        return [target_path]
    if not target_path.is_dir():
        return []

    for dp, dn, fn in os.walk(target_path):
        dn[:] = sorted(d for d in dn if d not in exclude_set)
        dp_path = Path(dp)
        for name in fn:
            files.append(dp_path / name)
    return sorted(files)


def compute_tree_manifest(
    root: Path,
    target_rel: str,
    *,
    exclude_dirs: Sequence[str] = (".git", "target", ".lake", "__pycache__"),
) -> TreeManifest:
    """Compute sorted deterministic SHA-256 manifest matching `spec_step1_contracts` format."""
    files = _collect_manifest_target_files(root, target_rel, exclude_dirs)
    entries: list[tuple[str, int, str]] = []
    lines: list[str] = []
    total_bytes = 0
    for fpath in files:
        raw = fpath.read_bytes()
        size = len(raw)
        digest = hashlib.sha256(raw).hexdigest()
        rel = fpath.relative_to(root).as_posix()
        total_bytes += size
        entries.append((rel, size, digest))
        lines.append(f"{rel}\t{size}\t{digest}\n")

    manifest_sha = hashlib.sha256("".join(lines).encode("utf-8")).hexdigest()
    return TreeManifest(
        root_rel=target_rel,
        file_count=len(entries),
        total_bytes=total_bytes,
        manifest_sha256=manifest_sha,
        entries=tuple(entries),
    )


def verify_preservation_baseline(
    repo_root: Path,
    baseline_path: Path | None = None,
    *,
    fast_only: bool = False,
) -> PreservationDiff:
    """Verify Contract 4 preserved file sets match expected counts, byte totals, and SHA-256."""
    expected_specs: dict[str, dict[str, Any]]
    if baseline_path is not None:
        raw_base = load_json_strict(baseline_path)
        expected_specs = dict(raw_base.get("targets", raw_base))
    else:
        default_baseline = repo_root / "tests/e2e_rust_architecture/preservation_baseline.json"
        if default_baseline.is_file():
            raw_base = load_json_strict(default_baseline)
            expected_specs = dict(raw_base.get("targets", raw_base))
        else:
            expected_specs = PINNED_PRESERVATION_SPECS

    mismatches: list[str] = []
    checked: dict[str, dict[str, Any]] = {}
    for target_rel, spec in sorted(expected_specs.items()):
        if fast_only and not spec.get("fast", True):
            continue
        actual = compute_tree_manifest(repo_root, target_rel)
        exp_count = int(spec["file_count"])
        exp_bytes = int(spec["total_bytes"])
        exp_sha = str(spec["manifest_sha256"])

        matched = (
            actual.file_count == exp_count
            and actual.total_bytes == exp_bytes
            and actual.manifest_sha256 == exp_sha
        )
        checked[target_rel] = {
            "expected_count": exp_count,
            "actual_count": actual.file_count,
            "expected_bytes": exp_bytes,
            "actual_bytes": actual.total_bytes,
            "expected_sha256": exp_sha,
            "actual_sha256": actual.manifest_sha256,
            "valid": matched,
        }
        if not matched:
            mismatches.append(
                f"{target_rel}: expected ({exp_count} files, {exp_bytes} B, {exp_sha[:12]}), "
                f"got ({actual.file_count} files, {actual.total_bytes} B, {actual.manifest_sha256[:12]})"
            )

    return PreservationDiff(valid=(len(mismatches) == 0), mismatches=tuple(mismatches), checked=checked)
