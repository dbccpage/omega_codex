"""Evaluate learning through inward collaborator ports. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
from dataclasses import asdict
from typing import Sequence

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError
from omega_engine.moscow.operads.domain.autopoiesis.learning import (
    CallerContext,
    EvaluationPort,
    LearningBlocked,
    LearningEpisodeV1,
    LearningStorePort,
    LearningWorkspacePort,
    ProposerPort,
    PublisherPort,
    canonical,
    digest,
)


class LearningService:
    """One bounded cycle. Expected failures retain their partial receipt."""

    def __init__(
        self,
        store: LearningStorePort,
        workspace: LearningWorkspacePort,
        proposer: ProposerPort | None = None,
        evaluations: Sequence[EvaluationPort] = (),
        publisher: PublisherPort | None = None,
    ) -> None:
        self.store, self.workspace, self.proposer, self.publisher = (
            store,
            workspace,
            proposer,
            publisher,
        )
        self.evaluations = {evaluation.evaluation_id: evaluation for evaluation in evaluations}

    @staticmethod
    def _available(context: CallerContext | None) -> Result[None, AutopoiesisError]:
        if context is None:
            return Err(
                AutopoiesisError(
                    "CALLER_CONFIGURATION_MISSING", "CALLER_CONFIGURATION_MISSING", blocked=True
                )
            )
        try:
            context.require_available()
            return Ok(None)
        except LearningBlocked as error:
            return Err(
                AutopoiesisError(error.message.split(":", 1)[0], error.message, blocked=True)
            )

    def run(
        self, episode: LearningEpisodeV1, context: CallerContext | None, *, retry: bool = False
    ) -> Result[dict, AutopoiesisError]:
        if episode.origin == "autop":
            return self.store.finish_receipt(
                digest(["suppressed", episode.episode_id]),
                {
                    "episode_id": episode.episode_id,
                    "source_hashes": [source.sha256 for source in episode.sources],
                    "mode": "learning",
                    "overall_status": "NO_CHANGE",
                    "reason": "RECURSION_SUPPRESSED",
                },
            )
        queued = self.store.enqueue(episode)
        if queued.is_err:
            return queued
        return self.store.run_serial(
            queued.value,
            lambda session, previous: self._run_session(
                queued.value, episode, context, session, previous
            ),
            retry=retry,
        )

    def _run_session(
        self, job_id, episode, context, session, previous
    ) -> Result[dict, AutopoiesisError]:
        if previous is not None:
            if previous["overall_status"] in {"FAILED", "BLOCKED"}:
                return Err(
                    AutopoiesisError(
                        previous.get("error_code", "LEARNING_" + previous["overall_status"]),
                        previous.get("reason", ""),
                        blocked=previous["overall_status"] == "BLOCKED",
                        partial={"receipt": previous},
                    )
                )
            return Ok(previous)
        details = {
            "episode_id": episode.episode_id,
            "mode": "learning",
            "repository_revision": episode.repository_revision,
            "source_hashes": [source.sha256 for source in episode.sources],
        }
        executor = getattr(self.proposer, "executor", None)
        trace_start = len(getattr(executor, "trace_refs", ()))

        def failed(error: AutopoiesisError) -> Result[dict, AutopoiesisError]:
            details["model_trace_hashes"] = list(getattr(executor, "trace_refs", ()))[trace_start:]
            receipt = {
                **details,
                "overall_status": "BLOCKED" if error.blocked else "FAILED",
                "reason": error.message,
                "error_code": error.code,
                "partial_evidence": error.partial,
            }
            saved = session.finish(job_id, receipt)
            if saved.is_err:
                return Err(
                    saved.error.with_partial(
                        operation_error={
                            "code": error.code,
                            "message": error.message,
                            "partial": error.partial,
                        },
                        attempted_receipt=receipt,
                    )
                )
            return Err(error.with_partial(receipt=saved.value))

        def blocked(code: str) -> Result[dict, AutopoiesisError]:
            return failed(AutopoiesisError(code, code, blocked=True))

        available = self._available(context)
        if available.is_err:
            return failed(available.error)
        details["caller"] = {
            "provider": context.provider,
            "model": context.model,
            "budget_reference": context.budget_reference,
            "remaining_before": context.budget.remaining_microusd,
        }
        if self.proposer is None:
            return blocked("PROPOSER_UNAVAILABLE")
        if not self.evaluations:
            return blocked("INDEPENDENT_EVALUATOR_UNAVAILABLE")
        sources = {}
        for source in episode.sources:
            loaded = self.store.vault.get_file(source.sha256)
            if loaded.is_err:
                return failed(loaded.error)
            if loaded.value is None:
                return blocked("SOURCE_BYTES_UNAVAILABLE")
            try:
                sources[source.sha256] = loaded.value.decode("utf-8")
            except UnicodeDecodeError as error:
                return failed(AutopoiesisError("SOURCE_ENCODING_INVALID", str(error)))
        scopes = {
            path
            for suite in self.evaluations.values()
            for path in getattr(suite, "allowed_paths", ())
        }
        catalog = self.workspace.catalog(episode, allowed_paths=scopes)
        if catalog.is_err:
            return failed(catalog.error)
        proposed = self.proposer.propose(episode, sources, catalog.value, context)
        if proposed.is_err:
            return failed(proposed.error)
        candidate = proposed.value
        if candidate is None:
            return session.finish(
                job_id, {**details, "overall_status": "NO_CHANGE", "reason": "NO_SUPPORTED_CHANGE"}
            )
        details["candidate"] = asdict(candidate)
        if not candidate.source_hashes or not set(candidate.source_hashes).issubset(sources):
            return failed(
                AutopoiesisError(
                    "CANDIDATE_SOURCE_BINDING_INVALID",
                    "Candidate source binding is absent or foreign",
                )
            )
        lookup = session.lookup_lesson(candidate.lesson_id)
        if lookup.is_err:
            return failed(lookup.error)
        known = lookup.value
        if (
            known
            and known.outcome in {"VALIDATED", "REJECTED"}
            and known.candidate_id == candidate.candidate_id
        ):
            return session.finish(
                job_id,
                {
                    **details,
                    "overall_status": "NO_CHANGE",
                    "reason": "LESSON_ALREADY_REVIEWED",
                    "pr_url": known.url,
                },
            )
        suite = self.evaluations.get(candidate.evaluation_id)
        if suite is None:
            return blocked("INDEPENDENT_EVALUATOR_UNAVAILABLE")
        if not {"motivating", "applicable", "non_applicable"}.issubset(
            {case.role for case in suite.cases}
        ):
            return blocked("HELD_OUT_CASES_MISSING")
        if candidate.motivating_case not in {
            case.case_id for case in suite.cases if case.role == "motivating"
        }:
            return failed(
                AutopoiesisError(
                    "MOTIVATING_CASE_INVALID",
                    "Motivating case is not in the fixed evaluation suite",
                )
            )
        if len({case.case_id for case in suite.cases}) != len(suite.cases):
            return failed(
                AutopoiesisError("EVALUATION_CASE_IDS_INVALID", "Duplicate evaluation case ids")
            )
        oracle_hash = digest([asdict(case) for case in suite.cases])
        oracle = canonical(
            {
                "cases": [asdict(case) for case in suite.cases],
                "commands": getattr(suite, "commands", {}),
                "allowed_paths": list(getattr(suite, "allowed_paths", ())),
                "model_dependent": suite.model_dependent,
            }
        )
        oracle_source_hash = hashlib.sha256(oracle).hexdigest()
        stored = self.store.vault.put_file(oracle, oracle_source_hash)
        if stored.is_err:
            return failed(stored.error)
        details["oracle_source_sha256"] = oracle_source_hash
        prepared = self.workspace.prepare(job_id, candidate, suite)
        if prepared.is_err:
            return failed(prepared.error)
        path = prepared.value
        details["workspace"] = str(path)
        trials = 3 if suite.model_dependent else 1
        details["evaluation_attempts"] = []

        def evaluate(phase: str) -> Result[list[dict], AutopoiesisError]:
            rows = []
            for case in suite.cases:
                for trial in range(trials):
                    available = self._available(context)
                    if available.is_err:
                        return available
                    observed = suite.run(str(path), candidate, case, context, trial)
                    if observed.is_err:
                        return observed
                    observation = observed.value
                    observation_bytes = canonical(asdict(observation))
                    observation_hash = hashlib.sha256(observation_bytes).hexdigest()
                    stored = self.store.vault.put_file(observation_bytes, observation_hash)
                    if stored.is_err:
                        return Err(
                            stored.error.with_partial(
                                unpersisted_observation=asdict(observation),
                                phase=phase,
                                case=case.case_id,
                                trial=trial,
                            )
                        )
                    row = {
                        "case": case.case_id,
                        "role": case.role,
                        "trial": trial,
                        "passed": observation.output == case.expected,
                        "output_sha256": digest(observation.output),
                        "observation_sha256": observation_hash,
                        "invoked": list(observation.invoked),
                    }
                    rows.append(row)
                    details["evaluation_attempts"].append({"phase": phase, **row})
            return Ok(rows)

        evaluated = evaluate("baseline")
        if evaluated.is_err:
            return failed(evaluated.error)
        before = evaluated.value
        applied = self.workspace.apply(path, candidate, suite)
        if applied.is_err:
            return failed(applied.error)
        revision = applied.value
        details["candidate_revision"] = revision
        evaluated = evaluate("candidate")
        if evaluated.is_err:
            return failed(evaluated.error)
        after = evaluated.value
        if digest([asdict(case) for case in suite.cases]) != oracle_hash:
            return failed(
                AutopoiesisError("EVALUATION_ORACLE_CHANGED", "Evaluation oracle changed")
            )
        verified = self.workspace.verify(path, revision)
        if verified.is_err:
            return failed(verified.error)
        improved = any(
            not old["passed"] and new["passed"]
            for old, new in zip(before, after)
            if new["role"] == "motivating"
        )
        accepted = improved and all(row["passed"] for row in after)
        if candidate.kind in {"AGENT", "WORKFLOW", "SKILL"}:
            accepted = accepted and any(candidate.artifact_id in row["invoked"] for row in after)
        validation = {
            "candidate_id": candidate.candidate_id,
            "commit": revision,
            "oracle_sha256": oracle_hash,
            "oracle_source_sha256": oracle_source_hash,
            "before": before,
            "after": after,
            "trials": trials,
            "model": context.model,
            "provider": context.provider,
        }
        details["model_trace_hashes"] = list(getattr(executor, "trace_refs", ()))[trace_start:]
        details["validation"] = validation
        details["caller"]["remaining_after"] = context.budget.remaining_microusd
        if not accepted:
            recorded = session.record_lesson(
                candidate.lesson_id, candidate.candidate_id, "REJECTED"
            )
            if recorded.is_err:
                return failed(recorded.error)
            return blocked("BENEFIT_OR_RUNTIME_INVOCATION_NOT_ESTABLISHED")
        if self.publisher is None:
            return blocked("PR_PUBLISHER_UNAVAILABLE")
        published = self.publisher.publish(str(path), candidate, validation)
        if published.is_err:
            return failed(published.error)
        details["pr_url"] = published.value
        recorded = session.record_lesson(
            candidate.lesson_id, candidate.candidate_id, "VALIDATED", published.value
        )
        if recorded.is_err:
            return failed(recorded.error)
        return session.finish(
            job_id,
            {
                **details,
                "overall_status": "VALIDATED",
                "deployed": False,
                "subsequent_use": "NOT_OBSERVED",
            },
        )
