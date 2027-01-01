"""courage configuration — single source of truth for all paths and settings.

Loads from omega_engine.yaml (the ONE config file) and .env (API keys).

Canonical location: courage/infrastructure/configuration/
"""

import os
from pathlib import Path
from typing import Any


def _load_dotenv() -> None:
    """Load .env files into os.environ (API keys live here, not in YAML)."""
    for p in [Path.home() / ".env", Path(__file__).resolve().parent.parent.parent.parent / ".env"]:
        if p.exists():
            for line in p.read_text().splitlines():
                line = line.strip()
                if line and not line.startswith("#") and "=" in line:
                    k, v = line.split("=", 1)
                    if k.strip() not in os.environ:
                        os.environ[k.strip()] = v.strip()


def resolve_kernel_dir(root: Path) -> Path:
    """Resolve the anomalon_kernel directory from a project root."""
    kernel_dir = root / "anomalon_kernel"
    return kernel_dir if kernel_dir.is_dir() else root


def resolve_root() -> Path:
    """Resolve the project root from this file's location.

    Layout: anomalon/anomalon_kernel/courage/infrastructure/configuration/__init__.py
    """
    return Path(__file__).resolve().parent.parent.parent.parent.parent


def load_engine_config(root: Path | None = None) -> dict[str, Any]:
    """Load omega_engine.yaml — ONE FILE, ALL KNOBS, NO HUNTING."""
    root = root or resolve_root()
    kernel = resolve_kernel_dir(root)

    # The YAML lives in infrastructure/ — just another config file
    yaml_path = Path(__file__).resolve().parent.parent / "config.yaml"

    # Fallback: check kernel root (legacy)
    if not yaml_path.exists():
        yaml_path = kernel / "omega_engine.yaml"

    if not yaml_path.exists():
        return {}

    try:
        import yaml
        with open(yaml_path, "r", encoding="utf-8") as f:
            return yaml.safe_load(f) or {}
    except ImportError:
        # No PyYAML — return empty, paths still work from Paths class
        return {}


class Paths:
    """All filesystem paths used by courage. Computed lazily from root."""

    def __init__(self, root: Path | None = None):
        self.root = root or resolve_root()
        self.kernel = resolve_kernel_dir(self.root)
        # courage/ package dir — data dirs live here now
        self._courage = Path(__file__).resolve().parent.parent.parent

    # -- .cognition (under courage/) --
    @property
    def prep_area(self) -> Path:
        return self._courage / ".cognition" / "prep_area"

    @property
    def normalized_dir(self) -> Path:
        return self._courage / ".cognition" / ".external_knowledge_raw_data_source"

    # -- .intelligence (under courage/) --
    @property
    def knowledge_dir(self) -> Path:
        return self._courage / ".intelligence" / ".knowledge"

    @property
    def external_knowledge_dir(self) -> Path:
        return self.knowledge_dir / ".external_knowledge"

    @property
    def hardened_lambdas_dir(self) -> Path:
        return self.knowledge_dir / ".hardened_lambdas"

    @property
    def lambda_registry(self) -> Path:
        return self.hardened_lambdas_dir / "lambda_registry.jsonl"

    @property
    def finetuning_dir(self) -> Path:
        return self.knowledge_dir / ".finetuning"

    @property
    def trace_file(self) -> Path:
        return self.knowledge_dir / "immune_trace.jsonl"

    @property
    def crystallizations_file(self) -> Path:
        return self.knowledge_dir / "pontius_pilate_crystallizations.jsonl"

    # -- .codex (under omega_core/) --
    @property
    def adjacency_graph(self) -> Path:
        return self.kernel / "omega_core" / ".codex" / "lookup" / "lambda_adjacency_graph.json"

    @property
    def rules_registry(self) -> Path:
        return self.kernel / "omega_core" / ".rules" / "rules_registry.md"

    # -- omega_core --
    @property
    def omega_config_yaml(self) -> Path:
        return Path(__file__).resolve().parent.parent / "config.yaml"

    @property
    def target_dirs(self) -> list[Path]:
        """Possible locations for compiled Rust binaries."""
        return [
            Path.home() / "target" / "debug",
            self.kernel / "target" / "debug",
            self.kernel / "omega_core" / "target" / "debug",
        ]

    # -- scripts --
    @property
    def stamp_script(self) -> Path | None:
        candidates = [
            self.root / "scripts" / "stamp_kernel_headers.py",
            self.root.parent / "scripts" / "stamp_kernel_headers.py",
            Path.home() / "scripts" / "stamp_kernel_headers.py",
        ]
        for c in candidates:
            if c.exists():
                return c
        return None


# Load .env on import
_load_dotenv()
