from __future__ import annotations

import json
import re
from dataclasses import replace
from pathlib import Path
from uuid import uuid4
import yaml
from omega_engine_pfp.domain.value_objects.seat_turn import SeatTurnRequestV1
from omega_engine_woland.domain.providers.types import BudgetExceeded, ProviderConfigError
from omega_engine.moscow.operads.domain.autopoiesis.learning import (
    EvaluationCase,
    EvaluationObservation,
    FileChange,
    LearningBlocked,
    LearningCandidate,
    artifact_text_digest,
    canonical,
    digest,
)
from .git_learning import git_blob, safe_path
from .agent_learning_support import call_parent, compile_workflow_graph, reply_json
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError


class CommandEvaluationSuite:
    """Only caller-authored commands; candidates cannot supply an oracle or argv."""

    model_dependent = False

    def __init__(self, evaluation_id, cases, allowed_paths, commands):
        self.evaluation_id = evaluation_id
        self.cases = tuple((EvaluationCase(**c) if isinstance(c, dict) else c for c in cases))
        self.allowed_paths = tuple(allowed_paths)
        self.commands = commands

    def run(
        self, root, candidate, case, context, trial
    ) -> Result[EvaluationObservation, AutopoiesisError]:
        import subprocess

        try:
            return Ok(self._run(root, candidate, case, context, trial))
        except (OSError, subprocess.SubprocessError, UnicodeError) as error:
            return Err(
                AutopoiesisError(
                    "LEARNING_EVALUATION_FAILED",
                    str(error),
                    partial={"case_id": case.case_id, "trial": trial, "execution": "UNKNOWN"},
                )
            )

    def _run(self, root, candidate, case, context, trial):
        import subprocess

        result = subprocess.run(
            self.commands[case.case_id],
            cwd=root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=60,
            check=False,
        )
        return EvaluationObservation(
            json.dumps(
                {"returncode": result.returncode, "stdout": result.stdout.strip()}, sort_keys=True
            )
        )
