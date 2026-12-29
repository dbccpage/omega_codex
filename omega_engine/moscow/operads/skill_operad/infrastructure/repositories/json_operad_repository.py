"""JSON Repository for Operad Signatures, Compositions, Slices, and Traces.

AuthorityEffect: None.
"""

from __future__ import annotations
import json
from pathlib import Path
from typing import Any, Dict, List, Optional
from ...domain.evidence import DiagnosticObservation
from omega_engine.moscow.operads.domain.operad.operad import ColouredOperad
from omega_engine.moscow.operads.domain.operad.operation import OperationId, OperationSignature
from omega_engine.moscow.operads.domain.operad.operad_repository_error import OperadRepositoryError
from omega_engine.moscow.operads.domain.domain_error import DomainError
from omega_engine_operations.domain.rop.result import Err, Ok, Result


class JsonOperadRepository:
    """Repository loading and persisting operad definitions from JSON files."""

    def __init__(self, root_dir: Path) -> None:
        self.root_dir = root_dir
        self.signature_file = (
            root_dir / "json" / "operad_signature.json"
            if (root_dir / "json" / "operad_signature.json").is_file()
            else root_dir / "operad_signature.json"
        )
        self.composition_file = (
            root_dir / "json" / "composition_matrix.json"
            if (root_dir / "json" / "composition_matrix.json").is_file()
            else root_dir / "composition_matrix.json"
        )
        self.slices_file = (
            root_dir / "json" / "agent_capability_slices.json"
            if (root_dir / "json" / "agent_capability_slices.json").is_file()
            else root_dir / "agent_capability_slices.json"
        )
        self.trace_file = (
            root_dir / "json" / "diagnostic_trace.json"
            if (root_dir / "json" / "diagnostic_trace.json").is_file()
            else root_dir / "diagnostic_trace.json"
        )

    def _load_operad(self) -> ColouredOperad:
        operad = ColouredOperad()
        if self.signature_file.exists():
            data = json.loads(self.signature_file.read_text(encoding="utf-8"))
            entries = data.get("operations", []) if isinstance(data, dict) else data
            for entry in entries:
                op = OperationSignature.create(
                    op_id=entry["skill_id"],
                    source=entry["source_colours"],
                    target=entry["target_colour"],
                    arity=entry.get("arity"),
                    equivariant=entry.get("equivariant", False),
                    residual_effect=entry.get("residual_effect", "unknown"),
                )
                if op.is_err:
                    raise op.error
                admitted = operad.add_operation(op.value)
                if admitted.is_err:
                    raise admitted.error
        return operad

    def _load_composition_matrix(self) -> Dict[str, Any]:
        if not self.composition_file.exists():
            return {}
        return json.loads(self.composition_file.read_text(encoding="utf-8"))

    def _load_agent_capability_slices(self) -> Dict[str, Any]:
        if not self.slices_file.exists():
            return {}
        return json.loads(self.slices_file.read_text(encoding="utf-8"))

    def _load_evidence_traces(self) -> List[DiagnosticObservation]:
        if not self.trace_file.exists():
            return []
        try:
            records = json.loads(self.trace_file.read_text(encoding="utf-8"))
            obs = []
            for r in records:
                obs.append(
                    DiagnosticObservation(
                        skill_id=r.get("skill_id", "unknown"),
                        run_id=r.get("run_id", "unknown"),
                        phi_before=float(r.get("phi_before", 0.0)),
                        phi_after=float(r.get("phi_after", 0.0)),
                        delta_phi=float(r.get("delta_phi", 0.0)),
                        authority_effect="None",
                    )
                )
            return obs
        except (OSError, ValueError, TypeError, KeyError) as error:
            raise OperadRepositoryError(str(error)) from error

    def _save_operad_signatures(self, operad: ColouredOperad) -> None:
        signatures = [op.to_dict() for op in operad.operations.values() if not op.is_unit]
        self.signature_file.write_text(json.dumps(signatures, indent=2), encoding="utf-8")

    def load_operad(self) -> Result[ColouredOperad, OperadRepositoryError]:
        try:
            return Ok(self._load_operad())
        except (OSError, ValueError, TypeError, KeyError, DomainError) as error:
            return Err(OperadRepositoryError(str(error)))

    def load_composition_matrix(self) -> Result[Dict[str, Any], OperadRepositoryError]:
        try:
            return Ok(self._load_composition_matrix())
        except (OSError, ValueError, TypeError, KeyError, DomainError) as error:
            return Err(OperadRepositoryError(str(error)))

    def load_agent_capability_slices(self) -> Result[Dict[str, Any], OperadRepositoryError]:
        try:
            return Ok(self._load_agent_capability_slices())
        except (OSError, ValueError, TypeError, KeyError, DomainError) as error:
            return Err(OperadRepositoryError(str(error)))

    def load_evidence_traces(self) -> Result[List[DiagnosticObservation], OperadRepositoryError]:
        try:
            return Ok(self._load_evidence_traces())
        except (OSError, ValueError, TypeError, KeyError, DomainError) as error:
            return Err(OperadRepositoryError(str(error)))

    def save_operad_signatures(self, operad: ColouredOperad) -> Result[None, OperadRepositoryError]:
        try:
            return Ok(self._save_operad_signatures(operad))
        except (OSError, ValueError, TypeError, KeyError, DomainError) as error:
            return Err(OperadRepositoryError(str(error)))
