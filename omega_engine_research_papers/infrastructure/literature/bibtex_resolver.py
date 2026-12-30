"""BibTeX and literature spine reference resolver."""

from __future__ import annotations

from typing import Dict, Optional

from ...domain.models.bibliography import BibEntry
from ...domain.ports.literature_catalog_port import LiteratureCatalogPort


class BibtexResolver(LiteratureCatalogPort):
    """Adapter for resolving citations from .bib files and catalogs."""

    def __init__(self) -> None:
        self._entries: Dict[str, BibEntry] = {}

    def add_entry(self, entry: BibEntry) -> None:
        self._entries[entry.key] = entry

    def lookup_bib_entry(self, key: str) -> Optional[BibEntry]:
        return self._entries.get(key)

    def resolve_doi(self, doi: str) -> Optional[BibEntry]:
        for entry in self._entries.values():
            if entry.doi == doi:
                return entry
        return None

    def resolve_arxiv(self, arxiv_id: str) -> Optional[BibEntry]:
        for entry in self._entries.values():
            if entry.arxiv_id == arxiv_id:
                return entry
        return None

    def validate_spine_reference(self, spine_id: str, eadc_family: str) -> bool:
        # Standard validation of catalog spine alignment
        return bool(spine_id.strip() and eadc_family.strip())
