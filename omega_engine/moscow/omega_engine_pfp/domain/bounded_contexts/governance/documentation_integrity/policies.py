"""Pure path and content classification policies."""

from __future__ import annotations

from omega_engine_pfp.domain.shared_kernel.domain_constants import ExtensionKindConstant

MARKDOWN_SUFFIXES = {".md", ".markdown", ".mdown"}
STRUCTURED_DATA_SUFFIXES = {".json", ".jsonl", ".yaml", ".yml", ".toml"}

EXTENSION_KINDS: dict[str, str] = {
    ".ipynb": ExtensionKindConstant.NOTEBOOK.value,
    ".py": ExtensionKindConstant.SOURCE_CODE.value,
    ".rs": ExtensionKindConstant.SOURCE_CODE.value,
    ".svg": ExtensionKindConstant.ASSET.value,
    ".png": ExtensionKindConstant.ASSET.value,
    ".jpg": ExtensionKindConstant.ASSET.value,
    ".jpeg": ExtensionKindConstant.ASSET.value,
    ".gif": ExtensionKindConstant.ASSET.value,
    ".webp": ExtensionKindConstant.ASSET.value,
    ".mp4": ExtensionKindConstant.ASSET.value,
    ".mov": ExtensionKindConstant.ASSET.value,
    ".csv": ExtensionKindConstant.TABULAR_DATA.value,
    ".tsv": ExtensionKindConstant.TABULAR_DATA.value,
    ".mermaid": ExtensionKindConstant.DIAGRAM_SOURCE.value,
    ".gitkeep": ExtensionKindConstant.PLACEHOLDER.value,
    ".txt": ExtensionKindConstant.TEXT_RECORD.value,
    ".source": ExtensionKindConstant.TEXT_RECORD.value,
}


def extension_kind(path: str) -> str:
    leaf = str(path).replace("\\", "/").rsplit("/", 1)[-1]
    dot = leaf.rfind(".")
    suffix = leaf[dot:].lower() if dot > 0 else ""
    if suffix in MARKDOWN_SUFFIXES:
        return ExtensionKindConstant.MARKDOWN.value
    if suffix in STRUCTURED_DATA_SUFFIXES:
        return ExtensionKindConstant.STRUCTURED_DATA.value
    return EXTENSION_KINDS.get(suffix, ExtensionKindConstant.OTHER.value)


def is_document_relative_path(value: str) -> bool:
    return bool(
        value
        and not value.startswith(("/", "\\\\"))
        and "\\" not in value
        and all(part not in {"", ".", ".."} for part in value.split("/"))
    )
