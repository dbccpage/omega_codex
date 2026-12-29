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
import subprocess
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError


class ArtifactEvaluationSuite:
    model_dependent = True

    def __init__(self, evaluation_id, cases, allowed_paths, executor):
        self.evaluation_id = evaluation_id
        self.cases = tuple((EvaluationCase(**c) if isinstance(c, dict) else c for c in cases))
        self.allowed_paths = tuple(allowed_paths)
        self.executor = executor

    def run(
        self, root, candidate, case, context, trial
    ) -> Result[EvaluationObservation, AutopoiesisError]:
        try:
            return Ok(self._run(root, candidate, case, context, trial))
        except LearningBlocked as error:
            return Err(
                AutopoiesisError(error.message.split(":", 1)[0], error.message, blocked=True)
            )
        except AutopoiesisError as error:
            return Err(error)
        except (
            OSError,
            subprocess.SubprocessError,
            UnicodeError,
            json.JSONDecodeError,
            yaml.YAMLError,
        ) as error:
            return Err(
                AutopoiesisError(
                    "LEARNING_EVALUATION_FAILED",
                    str(error),
                    partial={"case_id": case.case_id, "trial": trial},
                )
            )

    def _run(self, root, candidate, case, context, trial):
        from .artifact_runtime import ArtifactRuntime

        if candidate.kind == "CODE_GATE":
            raise LearningBlocked("CODE_GATE_REQUIRES_COMMAND_EVALUATOR")
        return ArtifactRuntime(Path(root), self.executor, context).run(
            candidate.kind, candidate.artifact_id, case.prompt
        )
