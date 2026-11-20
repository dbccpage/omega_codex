"""Scaffold and align paper packages using the recovered Anomalon template."""

from __future__ import annotations

import datetime
import json
import os
import re
from pathlib import Path

TEMPLATE_ROOT = Path(__file__).resolve().parents[2] / "kits" / "paper_template"
PLACEHOLDER = re.compile(r"\{\{[A-Z_]+\}\}")
LOCAL_DIRECTORIES = {".git", ".lake", ".venv", ".pytest_cache", ".ruff_cache", "__pycache__", "target"}
ALIGN_FILES = (
    "code/deposit_paths.py",
    "code/generate_figures.py",
    "scripts/regen_sha256sums.py",
    "scripts/build_deposit_zip.py",
    "tools/rebuild_release.py",
    "tools/replay_lean_axiom_census.py",
    "verify_deposit.py",
    "LICENSE",
    "LICENSE-CODE",
)
ALIGN_DOCUMENTS = ("zenodo_metadata.json", "docs/descriptions.md", "docs/references.md")


def _check_template() -> None:
    if not (TEMPLATE_ROOT / "_template_monograph.md").is_file():
        raise FileNotFoundError(f"Paper template is missing at {TEMPLATE_ROOT}")


def _render_template(source: Path, replacements: dict[str, str]) -> bytes:
    raw = source.read_bytes()
    try:
        content = raw.decode("utf-8")
    except UnicodeDecodeError:
        return raw

    if source.name == "_template_monograph.md":
        # The recovered template uses doubled backslashes on display-math fences.
        # Pandoc's spine reader expects recognized math nodes in generated papers.
        for fence in (r"\\[", r"\\]"):
            content = re.sub(r"(?m)^" + re.escape(fence) + r"(?=\r?$)", "$$", content)

    def substitute(match: re.Match[str]) -> str:
        placeholder = match.group()
        if placeholder not in replacements:
            return placeholder
        value = replacements[placeholder]
        if source.suffix in {".json", ".ipynb", ".toml", ".yaml", ".py"}:
            return json.dumps(value, ensure_ascii=False)[1:-1]
        return value

    return PLACEHOLDER.sub(substitute, content).encode("utf-8")


def _write_asset(root: Path, relative: str, data: bytes) -> None:
    path = root / relative
    if not path.parent.resolve().is_relative_to(root):
        raise ValueError(f"Destination escapes the paper package: {relative}")
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)


def scaffold_paper_package(
    dest_dir: Path,
    slug: str,
    title: str,
    layer: str = "FOC",
    subtitle: str | None = None,
    publication_date: str | None = None,
) -> list[str]:
    """Create a paper in a new or empty directory from the recovered kit."""
    _check_template()
    if re.fullmatch(r"[a-z0-9][a-z0-9_-]*", slug) is None:
        raise ValueError("Paper slug must start with a lowercase letter or digit and contain only lowercase letters, digits, underscores, or hyphens.")
    dest_dir = dest_dir.resolve()
    if dest_dir.is_relative_to(TEMPLATE_ROOT):
        raise ValueError(f"Destination must be outside the source template: {dest_dir}")
    if dest_dir.exists() and (not dest_dir.is_dir() or any(dest_dir.iterdir())):
        raise ValueError(f"Destination must be a new or empty directory: {dest_dir}")
    date = datetime.date.fromisoformat(publication_date) if publication_date else datetime.date.today()
    dest_dir.mkdir(parents=True, exist_ok=True)
    replacements = {
        "{{PAPER_SLUG}}": slug,
        "{{PAPER_TITLE}}": title,
        "{{LAYER}}": layer.upper(),
        "{{PAPER_SUBTITLE}}": subtitle or f"Finite Obstruction Calculus and Operational Retraction under CODA-{layer}",
        "{{PUBLICATION_DATE}}": date.isoformat(),
        "{{PAPER_ABSTRACT}}": (
            f"This monograph formalizes operational retraction and finite obstruction bounds for {title} (CODA-{layer}). "
            "We construct exact rational certificates and evaluate boundary morphisms without ungrounded authority claims."
        ),
        "{{PAPER_IMPACT}}": "Provides reproducible exact obstruction certificates separating local linear repairs from global authority.",
        "{{PAPER_DESCRIPTION_HTML}}": f"Preprint and mechanized formal proofs for {title} (CODA-{layer}), authored by Jeremy H. Carroll.",
    }
    renamed_files = {
        "_template_monograph.md": f"{slug}_monograph.md",
        "_template_change_log.md": f"{slug}_change_log.md",
        "_template_claim_ledger.md": f"{slug}_claim_ledger.md",
        "code/_template_core.py": f"code/{slug}_core.py",
        "code/tests/test_template.py": f"code/tests/test_{slug}.py",
        "jupyter_notebooks/000_template_walkthrough.ipynb": f"jupyter_notebooks/000_{slug}_walkthrough.ipynb",
    }
    created = []
    for directory, subdirectories, files in os.walk(TEMPLATE_ROOT):
        subdirectories[:] = sorted(
            name for name in subdirectories
            if name not in LOCAL_DIRECTORIES and not (Path(directory) / name).is_symlink()
        )
        for filename in sorted(files):
            source = Path(directory) / filename
            if source.is_symlink() or source.suffix == ".pyc":
                continue
            relative = source.relative_to(TEMPLATE_ROOT).as_posix()
            destination = renamed_files.get(relative, relative)
            _write_asset(dest_dir, destination, _render_template(source, replacements))
            created.append(destination)
    return sorted(created)


def _paper_title(paper_dir: Path) -> str:
    candidates = [
        paper_dir / "paper.md",
        *sorted(paper_dir.glob("*_monograph.md")),
        *sorted(paper_dir.glob("*.md")),
    ]
    for manuscript in candidates:
        if not manuscript.is_file():
            continue
        text = manuscript.read_text(encoding="utf-8", errors="replace")
        title = re.search(r"""(?m)^title:\s*["']?([^"'\n]+)""", text)
        if title:
            return title[1].strip()
        for line in text.splitlines():
            if line.startswith("# "):
                return line[2:].strip()
    return paper_dir.name


def align_paper_package(paper_dir: Path) -> list[str]:
    """Add missing kit assets under a paper directory, preserving authored files."""
    _check_template()
    paper_dir = paper_dir.resolve()
    if paper_dir.is_relative_to(TEMPLATE_ROOT):
        raise ValueError(f"Paper directory must be outside the source template: {paper_dir}")
    if not paper_dir.is_dir():
        raise FileNotFoundError(f"Paper directory not found: {paper_dir}")

    title = _paper_title(paper_dir)
    replacements = {
        "{{PAPER_TITLE}}": title,
        "{{LAYER}}": "FOC",
        "{{PUBLICATION_DATE}}": datetime.date.today().isoformat(),
        "{{PAPER_DESCRIPTION_HTML}}": f"Preprint and mechanized formal proofs for {title}.",
    }
    added = []
    for asset in (*ALIGN_FILES, *ALIGN_DOCUMENTS):
        source = TEMPLATE_ROOT / asset
        destination = paper_dir / asset
        if not source.is_file() or destination.exists() or destination.is_symlink():
            continue
        data = _render_template(source, replacements) if asset in ALIGN_DOCUMENTS else source.read_bytes()
        try:
            _write_asset(paper_dir, asset, data)
        except FileExistsError:
            continue
        added.append(f"Added {asset}")
    return added
