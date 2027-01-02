"""Prompt Civilization's hash-chained genealogy store as the Woland lineage port.

Each bout is recorded as a re-entry lineage entry from its task to its receipt, with the
bout's blockers as structural deficiencies. The store is append-only and refuses a
conflicting entry for an existing child.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from collections.abc import Sequence
from pathlib import Path

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_prompt_civilization.domain.models import GenealogyEntryV1
from omega_engine_prompt_civilization.infrastructure.genealogy_adapter import (
    FileGenealogyAdapter,
)
from omega_engine_woland.domain.connection import ConnectionReceiptV1, EstateName, disconnected
from omega_engine_woland.domain.specialization import PortName

from .probe_support import observed, refusal, run_probe

_LOCUS = "omega_engine_woland.infrastructure.estates.prompt_civ_genealogy"
RE_ENTRY_REASON = "WOLAND_SWARM_BOUT"


def woland_custody_scope(swarm_type: str) -> str:
    """Scope label a bout asks the prompt ledger to approve. AuthorityEffect: None."""
    if type(swarm_type) is not str or not swarm_type or swarm_type != swarm_type.strip():
        raise ValueError("CUSTODY_SCOPE_INVALID")
    return f"woland.bout:{swarm_type}"


class PromptCivGenealogyAdapter:
    estate = EstateName.PROMPT_CIVILIZATION
    port = PortName.PROMPT_GENEALOGY
    adapter_id = "prompt_civilization.file_genealogy"

    def __init__(self, lineage_file: Path, custody_ledger=None) -> None:
        self.lineage_file = Path(lineage_file)
        self.custody_ledger = custody_ledger

    @staticmethod
    def _entry(
        parent_key: str, child_key: str, deficiencies: Sequence[str], guidance: str
    ) -> GenealogyEntryV1:
        # The store takes normalized, unique, non-empty text; blockers are trimmed and
        # deduplicated in order rather than refused for surrounding whitespace.
        cleaned = tuple(dict.fromkeys(item.strip() for item in deficiencies if item.strip()))
        return GenealogyEntryV1(
            parent_run_key=parent_key,
            child_run_key=child_key,
            structural_deficiencies=cleaned,
            concrete_fixes=(),
            next_run_guidance=guidance.strip(),
            re_entry_reason=RE_ENTRY_REASON,
        )

    def record_lineage(
        self, parent_key: str, child_key: str, deficiencies: Sequence[str], guidance: str
    ) -> Result[str, Refusal]:
        try:
            entry = self._entry(parent_key, child_key, deficiencies, guidance)
        except (TypeError, ValueError) as exc:
            return Err(refusal("GENEALOGY_ENTRY_INVALID", exc, _LOCUS))
        recorded = FileGenealogyAdapter(self.lineage_file).record_lineage(entry)
        if isinstance(recorded, Err):
            return recorded
        return Ok(entry.lineage_id)

    def check_custody(self, genome_id: str, scope: str) -> Result[str, Refusal]:
        """Read whether the ledger approved this genome for the bout scope.

        The spine never submits or applies a review. A missing ledger is
        ``CUSTODY_UNCHECKED``. A prompt that is not on the ledger is
        ``CUSTODY_NOT_ADMITTED``. AuthorityEffect: None.
        """
        if self.custody_ledger is None:
            return Err(Refusal("CUSTODY_UNCHECKED", "no prompt custody ledger is bound", _LOCUS))
        try:
            genome = self.custody_ledger.genome(genome_id)
            approved = self.custody_ledger.approved(genome, scope)
        except KeyError:
            return Err(Refusal("CUSTODY_NOT_ADMITTED", "prompt is not on the custody ledger", _LOCUS))
        except PermissionError as exc:
            message = str(exc)
            if message == "PROMPT_NOT_ADMITTED":
                return Err(Refusal("CUSTODY_NOT_ADMITTED", message, _LOCUS))
            if message == "REFUSE_SCOPE_ESCALATION":
                return Err(Refusal("CUSTODY_SCOPE_REFUSED", message, _LOCUS))
            return Err(Refusal("CUSTODY_CHECK_FAILED", f"{type(exc).__name__}: {message}", _LOCUS))
        except Exception as exc:
            return Err(Refusal("CUSTODY_CHECK_FAILED", f"{type(exc).__name__}: {exc}", _LOCUS))
        return Ok(approved.decision_id)

    def probe(self, scratch_root: str) -> ConnectionReceiptV1:
        def body() -> ConnectionReceiptV1:
            path = Path(scratch_root) / "swarm_lineage.jsonl"
            entry = self._entry(
                "task:connection-probe", "bout:connection-probe", ("probe deficiency",), "probe"
            )
            recorded = FileGenealogyAdapter(path).record_lineage(entry)
            if isinstance(recorded, Err):
                return disconnected(self.estate, self.port, self.adapter_id, recorded.error.code)
            read_back = FileGenealogyAdapter(path).get_lineage(entry.child_run_key)
            if isinstance(read_back, Err) or read_back.value != entry:
                return disconnected(
                    self.estate, self.port, self.adapter_id, "lineage entry not read back"
                )
            raw = path.read_bytes()
            sealed = json.loads(raw.splitlines()[0])
            if sealed["payload"]["lineage_id"] != entry.lineage_id:
                return disconnected(
                    self.estate, self.port, self.adapter_id, "sealed record differs"
                )
            return observed(
                self.estate,
                self.port,
                self.adapter_id,
                raw,
                "appended one sealed lineage record and read it back",
            )

        return run_probe(self.estate, self.port, self.adapter_id, body)


__all__ = ["RE_ENTRY_REASON", "PromptCivGenealogyAdapter", "woland_custody_scope"]
