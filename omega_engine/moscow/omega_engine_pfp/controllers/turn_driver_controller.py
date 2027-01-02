"""Turn Driver Controller with strict descent gating and cemetery routing (U05).

Coordinates:
- Prompt artifact rendering (delegating to DriveTurnUseCase.compile_next_prompt)
- Candidate step execution against strict descent invariant (delegating to DriveTurnUseCase.execute_step)
- Writing accepted moves to ddc_trace.jsonl via ITurnDriverJournal
- Writing rejected/non-descending moves to cemetery.jsonl via ITurnDriverJournal
AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any, Sequence

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_pfp.domain.entities.turn_driver_state import (
    DriverMovePacket,
    EngineTurnStateV1,
    PromptPolicyV1,
)
from omega_engine_pfp.domain.immune.danger_gate import (
    Signal1AstMatch,
    Signal2DangerState,
)
from omega_engine_pfp.domain.immune.turn_loop_wiring import (
    TurnLoopImmuneCoordinator,
)
from omega_engine_pfp.domain.ports.turn_driver_journal import ITurnDriverJournal
from omega_engine_pfp.use_cases.drive_turn import (
    CODE_QUARANTINED,
    STATUS_REJECTED_MALFORMED,
    STATUS_REJECTED_NON_DESCENT,
    STATUS_REJECTED_UNVERIFIED,
    DriveTurnUseCase,
)

# Re-export domain entities for full backwards compatibility
__all__ = [
    "DriverMovePacket",
    "EngineTurnStateV1",
    "PromptPolicyV1",
    "TurnDriverController",
]


class TurnDriverController:
    """Controller orchestrating turn driving requests and state transitions via DriveTurnUseCase."""

    def __init__(
        self,
        trace_dir: Path,
        state: EngineTurnStateV1,
        policy: PromptPolicyV1,
        host: Any | None = None,
        immune_coordinator: TurnLoopImmuneCoordinator | None = None,
        journal: ITurnDriverJournal | None = None,
        use_case: DriveTurnUseCase | None = None,
    ) -> None:
        self.trace_dir = trace_dir
        self.state = state
        self.policy = policy
        if host is not None:
            self.host = host
        else:
            import importlib
            _ffi = importlib.import_module("omega_engine_pfp.ffi")
            self.host = _ffi.get_default_host()
        if immune_coordinator is None:
            import importlib

            importlib.import_module("omega_engine_pfp.entrypoints.composition_root")
        self.immune_coordinator = immune_coordinator or TurnLoopImmuneCoordinator()
        if journal is not None:
            self.journal = journal
        else:
            from omega_engine_pfp.entrypoints.composition_root import (
                create_file_turn_driver_journal,
            )

            self.journal = create_file_turn_driver_journal(trace_dir)
        self.use_case = use_case or DriveTurnUseCase(
            host=self.host,
            journal=self.journal,
            immune_coordinator=self.immune_coordinator,
        )
        self.ddc_trace_path = self.journal.ddc_trace_path
        self.cemetery_path = self.journal.cemetery_path

    def next_prompt(self) -> Result[dict[str, Any], Refusal]:
        """Compile the native driver prompt via the drive-turn use case."""
        return self.use_case.compile_next_prompt(self.state, self.policy)

    def step(
        self,
        candidate: DriverMovePacket,
        signal1_matches: Sequence[Signal1AstMatch] = (),
        signal2_danger: Signal2DangerState | None = None,
        detector_votes: int = 1,
    ) -> Result[EngineTurnStateV1, Refusal]:
        """Evaluates candidate move against immune checkpoints and strict descent invariant via use case."""
        result = self.use_case.execute_step(
            state=self.state,
            candidate=candidate,
            signal1_matches=signal1_matches,
            signal2_danger=signal2_danger,
            detector_votes=detector_votes,
        )
        if result.is_ok:
            new_state, _ = result.unwrap()
            self.state = new_state
            return Ok(self.state)

        refusal = result.unwrap_err()
        # Increment cemetery count only when rejection or quarantine was successfully recorded
        if refusal.code in (
            CODE_QUARANTINED,
            STATUS_REJECTED_NON_DESCENT,
            STATUS_REJECTED_MALFORMED,
            STATUS_REJECTED_UNVERIFIED,
        ):
            self.state.cemetery_count += 1

        return Err(refusal)
