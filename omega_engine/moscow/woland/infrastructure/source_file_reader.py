"""Filesystem reader adapter for Woland domain spec and package loaders.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path


class FilesystemSourceFileReaderAdapter:
    """Default filesystem implementation of SourceFileReaderPort."""

    def load_yaml_files(self, directory: Path) -> tuple[tuple[str, bytes], ...]:
        if not directory.is_dir():
            return ()
        return tuple(
            (yf.name, yf.read_bytes()) for yf in sorted(directory.glob("*.yaml"))
        )

    def load_package_text_files(
        self,
        root: Path,
        *,
        suffixes: frozenset[str],
        skip_dir_names: frozenset[str],
    ) -> tuple[tuple[str, str], ...]:
        docs: list[tuple[str, str]] = []
        for path in sorted(root.rglob("*")):
            if not path.is_file():
                continue
            if path.suffix.lower() not in suffixes:
                continue
            rel_parts = path.relative_to(root).parts
            if any(p in skip_dir_names for p in rel_parts[:-1]):
                continue
            rel = path.relative_to(root).as_posix()
            try:
                text = path.read_text(encoding="utf-8")
            except (UnicodeDecodeError, OSError):
                continue
            docs.append((rel, text))
        return tuple(docs)


__all__ = ["FilesystemSourceFileReaderAdapter"]
