"""Pharmacy catalog and antibody JSON adapter.

Manages loading and merging antibodies into:
  _intelligence/antibodies/pharmacy_catalog.json
and writing individual antibody files under:
  _intelligence/antibodies/ab_<id>.json

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any, Sequence
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError
from ..fs.fs_text_store import FsTextStore

from omega_engine.moscow.operads.domain.autopoiesis.entities import MinedAntibody
from omega_engine.moscow.operads.domain.autopoiesis.ports import PharmacyCatalogPort


class JsonPharmacyAdapter(PharmacyCatalogPort):
    """Filesystem adapter for managing antibody JSON files and pharmacy catalog."""

    def __init__(self, antibodies_dir: Path | str) -> None:
        self.antibodies_dir = Path(antibodies_dir).resolve()
        self.catalog_path = self.antibodies_dir / "pharmacy_catalog.json"
        self.antibodies_dir.mkdir(parents=True, exist_ok=True)
        self.store = FsTextStore(self.antibodies_dir)

    def load_catalog(self) -> Result[dict[str, Any], AutopoiesisError]:
        """Loads the current pharmacy catalog or initializes a new one."""
        read = self.store.read(self.catalog_path.name)
        if read.is_err:
            return Err(AutopoiesisError("PHARMACY_READ_FAILED", read.error.message))
        if read.value is None:
            return Ok(
                {
                    "catalog_version": "1.0.0",
                    "authority_effect": "None",
                    "antibodies": {},
                }
            )
        try:
            catalog = json.loads(read.value)
        except json.JSONDecodeError as error:
            return Err(AutopoiesisError("PHARMACY_CATALOG_INVALID", str(error)))
        if (
            type(catalog) is not dict
            or type(catalog.get("antibodies")) is not dict
            or any(
                type(entry) is not dict or type(entry.get("times_seen", 1)) is not int
                for entry in catalog["antibodies"].values()
            )
        ):
            return Err(AutopoiesisError("PHARMACY_CATALOG_INVALID", "Invalid catalog entries"))
        return Ok(catalog)

    def save_antibody(self, antibody: MinedAntibody) -> Result[Path, AutopoiesisError]:
        """Persists an individual antibody JSON record."""
        target_path = self.antibodies_dir / f"{antibody.antibody_id}.json"
        if not re.fullmatch(r"[A-Za-z0-9_-]{1,128}", antibody.antibody_id):
            return Err(AutopoiesisError("PHARMACY_ID_INVALID", "Invalid antibody ID"))
        payload = antibody.to_dict()
        written = self.store.write(target_path.name, json.dumps(payload, indent=2, sort_keys=True))
        if written.is_err:
            return Err(
                AutopoiesisError(
                    "PHARMACY_WRITE_FAILED",
                    written.error.message,
                    partial={"antibody_id": antibody.antibody_id, "applied": written.error.applied},
                )
            )
        return Ok(target_path)

    def merge_antibodies(
        self, antibodies: Sequence[MinedAntibody]
    ) -> Result[int, AutopoiesisError]:
        """Merges candidate antibodies into the catalog, incrementing sightings or creating entries."""
        loaded = self.load_catalog()
        if loaded.is_err:
            return loaded
        catalog = loaded.value
        entries = catalog.setdefault("antibodies", {})
        updated_count = 0
        saved = []

        for ab in antibodies:
            aid = ab.antibody_id
            if aid in entries:
                existing = entries[aid]
                existing["times_seen"] = existing.get("times_seen", 1) + 1
                updated_count += 1
            else:
                entries[aid] = ab.to_dict()
                entries[aid]["times_seen"] = 1
                updated_count += 1
            # Also ensure individual file is written
            written = self.save_antibody(ab)
            if written.is_err:
                return Err(
                    written.error.with_partial(saved_antibodies=saved, catalog_updated=False)
                )
            saved.append(aid)

        written = self.store.write(
            self.catalog_path.name, json.dumps(catalog, indent=2, sort_keys=True)
        )
        if written.is_err:
            return Err(
                AutopoiesisError(
                    "PHARMACY_WRITE_FAILED",
                    written.error.message,
                    partial={"saved_antibodies": saved, "catalog_updated": written.error.applied},
                )
            )
        return Ok(updated_count)
