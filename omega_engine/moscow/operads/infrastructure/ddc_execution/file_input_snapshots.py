"""Prepare bounded, immutable input bytes without evaluator side effects."""

from pathlib import Path
from typing import Sequence
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.ddc_execution.evaluator_descriptor import EvaluatorDescriptor
from omega_engine.moscow.operads.domain.ddc_execution.input_snapshot import InputSnapshot
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from .trace_files import read_bounded


class FileInputSnapshots:
    def __init__(self, repo_root: Path) -> None:
        self.root = repo_root.absolute()

    def prepare(
        self, inputs: Sequence[str], descriptor: EvaluatorDescriptor
    ) -> Result[tuple[InputSnapshot, ...], TraceError]:
        validation = descriptor.validate()
        if isinstance(validation, Err):
            return validation
        try:
            if (
                not isinstance(inputs, Sequence)
                or isinstance(inputs, (str, bytes))
                or len(inputs) > 64
            ):
                return Err(
                    TraceError("INPUT_SNAPSHOT_INVALID", "Inputs must be a bounded sequence")
                )
            snapshots = []
            total = 0
            for label in inputs:
                if type(label) is not str or len(label.encode("utf-8")) > 4096:
                    return Err(
                        TraceError("INPUT_SNAPSHOT_INVALID", "Input labels must be bounded text")
                    )
                if descriptor.input_kind == "text":
                    raw = label.encode("utf-8")
                else:
                    path = Path(label)
                    if not path.is_absolute():
                        path = self.root / path
                    raw = read_bounded(self.root, path, descriptor.max_input_bytes)
                total += len(raw)
                if total > descriptor.max_input_bytes:
                    return Err(
                        TraceError(
                            "INPUT_SNAPSHOT_TOO_LARGE", "Input bytes exceed evaluator budget"
                        )
                    )
                snapshots.append(InputSnapshot(label, raw))
            return Ok(tuple(snapshots))
        except TraceError as exc:
            return Err(exc)
        except (OSError, UnicodeError) as exc:
            return Err(TraceError("INPUT_SNAPSHOT_UNAVAILABLE", str(exc)))
