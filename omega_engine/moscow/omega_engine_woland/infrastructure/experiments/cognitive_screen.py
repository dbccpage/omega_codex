"""Defensive catalog screen. The default screens nothing. AuthorityEffect: None.

This adapter reads indicator text. It writes no file and sends nothing.
"""

from __future__ import annotations

import json
from pathlib import Path

from omega_engine_governance.anomalon_councils.cognitive_warfare_evaluator import (
    CognitiveWarfareEvaluator,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_woland.domain.cognitive_screen import (
    CognitiveScreenInputV1,
    CognitiveScreenVerdictV1,
)

_LOCUS = "omega_engine_woland.infrastructure.experiments.cognitive_screen"


def _verdict(
    status: str,
    item: CognitiveScreenInputV1,
    matched_uids: tuple[str, ...] = (),
    matched_indicators: dict[str, tuple[str, ...]] | None = None,
) -> CognitiveScreenVerdictV1:
    return CognitiveScreenVerdictV1(
        status=status,
        matched_uids=matched_uids,
        matched_indicators={} if matched_indicators is None else matched_indicators,
        carried_residuals=item.carried_residuals,
    )


class NullCognitiveScreen:
    def screen(self, item: CognitiveScreenInputV1) -> Result[CognitiveScreenVerdictV1, Refusal]:
        return Ok(_verdict("NOT_SCREENED", item))


class ExploitCatalogCognitiveScreen:
    """Match bout text against catalog detection indicators. Severity is ignored."""

    def __init__(self, catalog_path: Path) -> None:
        self.catalog_path = Path(catalog_path)
        self._rows: tuple[tuple[str, tuple[str, ...]], ...] | None = None

    def _load(self) -> Result[tuple[tuple[str, tuple[str, ...]], ...], Refusal]:
        if self._rows is not None:
            return Ok(self._rows)
        try:
            raw = self.catalog_path.read_text(encoding="utf-8")
        except OSError as exc:
            return Err(Refusal(
                "COGNITIVE_SCREEN_UNAVAILABLE",
                f"{type(exc).__name__}: {exc}",
                _LOCUS,
            ))
        rows: dict[str, tuple[str, ...]] = {}
        for line_number, line in enumerate(raw.splitlines(), start=1):
            if not line.strip():
                continue
            try:
                record = json.loads(line)
            except json.JSONDecodeError as exc:
                return Err(Refusal(
                    "COGNITIVE_SCREEN_UNAVAILABLE",
                    f"catalog line {line_number} is not JSON: {type(exc).__name__}",
                    _LOCUS,
                ))
            uid = record.get("uid")
            properties = record.get("properties")
            if type(uid) is not str or not isinstance(properties, dict):
                continue
            indicators = properties.get("detection_indicators")
            if type(indicators) is not list or not indicators:
                continue
            if any(type(item) is not str for item in indicators):
                continue
            if uid not in rows:
                rows[uid] = tuple(indicators)
        self._rows = tuple(rows.items())
        return Ok(self._rows)

    def screen(self, item: CognitiveScreenInputV1) -> Result[CognitiveScreenVerdictV1, Refusal]:
        if item.text is None:
            return Ok(_verdict("TEXT_ABSENT", item))
        loaded = self._load()
        if isinstance(loaded, Err):
            return loaded
        matched: dict[str, tuple[str, ...]] = {}
        for uid, indicators in loaded.value:
            observed = CognitiveWarfareEvaluator.evaluate_exploit(item.text, indicators, uid)
            if isinstance(observed, Err):
                return Err(Refusal(
                    "COGNITIVE_SCREEN_UNAVAILABLE",
                    observed.error.message,
                    _LOCUS,
                ))
            observation = observed.unwrap()
            if observation.status != "INDICATORS_MATCHED":
                continue
            matched[uid] = tuple(sorted(observation.matched_indicators))
        if not matched:
            return Ok(_verdict("NO_INDICATORS_MATCHED", item))
        uids = tuple(sorted(matched))
        return Ok(_verdict("INDICATORS_MATCHED", item, uids, {uid: matched[uid] for uid in uids}))


__all__ = ["ExploitCatalogCognitiveScreen", "NullCognitiveScreen"]
