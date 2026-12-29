"""Explicit experimental re-entry; ordinary learning completion hooks are unchanged."""

from dataclasses import asdict

from omega_engine.moscow.operads.domain.autopoiesis.research import HarnessCandidateV1, EvaluationReceiptV1
from omega_engine_operations.domain.rop.result import Err
from omega_engine_woland.domain.providers.types import ProviderError
import json


class HarnessCampaign:
    def __init__(self, *, spec, store, evaluator, proposer, select, controls, genealogy):
        self.spec, self.store, self.evaluator, self.proposer = spec, store, evaluator, proposer
        self.select, self.controls, self.genealogy = select, controls, genealogy

    def retain_lineage(self, occurrence, parent, candidate, reason, selected):
        recorded = self.genealogy.record_lineage(
            "candidate:" + parent,
            "occurrence:" + occurrence,
            () if selected == candidate else ("REJECTED_IMPROVEMENT",),
            json.dumps(
                {"candidate": candidate, "reason": reason, "selected": selected}, sort_keys=True
            ),
        )
        if isinstance(recorded, Err):
            raise RuntimeError("GENEALOGY_RETENTION_FAILED:" + recorded.error.code)
        self.store.record(
            occurrence + "/lineage",
            {
                "lineage": recorded.value,
                "parent": parent,
                "candidate": candidate,
                "selected": selected,
            },
        )

    def trajectory(
        self,
        reference,
        *,
        name,
        steps=6,
        phase="discovery",
        panel="selection",
        confirmation="confirmation",
    ):
        incumbent = reference
        evidence = self.evaluator.evaluate(
            incumbent, panel=panel, phase=phase, occurrence=name + "/initial"
        )
        for step in range(steps):
            occurrence = name + f"/step-{step}"
            existing = self.store.lookup(occurrence + "/decision")
            if existing:
                if existing["previous"] != incumbent.candidate_id:
                    raise ValueError("INCUMBENT_CHAIN_CHANGED")
                self.retain_lineage(
                    occurrence,
                    existing["previous"],
                    existing["proposed"],
                    existing["reason"],
                    existing["selected"],
                )
                incumbent = self.store.load(existing["selected"])
                restored = []
                for ref in existing["confirmation"]:
                    value = json.loads(self.store.get(ref))
                    value["evidence"] = tuple(value["evidence"])
                    row = EvaluationReceiptV1(**value)
                    if row.candidate == incumbent.candidate_id:
                        restored.append(row)
                evidence = tuple(restored)
                continue
            rejected = self.store.lookup(occurrence + "/rejected")
            if rejected:
                self.retain_lineage(
                    occurrence,
                    incumbent.candidate_id,
                    rejected.get("candidate", incumbent.candidate_id),
                    rejected["reason"],
                    incumbent.candidate_id,
                )
                continue
            proposal = self.store.lookup(occurrence + "/rewrite/proposal")
            try:
                candidate = (
                    self.store.load(proposal["candidate"])
                    if proposal
                    else self.proposer.propose(
                        incumbent,
                        occurrence=occurrence + "/rewrite",
                        evidence=evidence,
                        phase=phase,
                    )
                )
                if (
                    type(candidate) is not HarnessCandidateV1
                    or candidate.parent != incumbent.candidate_id
                ):
                    raise ValueError("STALE_PROPOSAL")
                controls = self.controls(candidate)
                if not controls:
                    self.retain_lineage(
                        occurrence,
                        incumbent.candidate_id,
                        candidate.candidate_id,
                        "INVARIANT_CONTROLS_FAILED",
                        incumbent.candidate_id,
                    )
                    self.store.record(
                        occurrence + "/rejected",
                        {
                            "parent": incumbent.candidate_id,
                            "candidate": candidate.candidate_id,
                            "reason": "INVARIANT_CONTROLS_FAILED",
                        },
                    )
                    continue
            except ProviderError:
                raise
            except (ValueError, TypeError, KeyError, SyntaxError) as exc:
                # Infrastructure/budget errors are not rejected model proposals.
                if hasattr(exc, "code") or exc.__class__.__name__ == "ProviderError":
                    raise
                self.store.record(
                    occurrence + "/rejected",
                    {
                        "parent": incumbent.candidate_id,
                        "reason": type(exc).__name__,
                        "detail": str(exc)[:256],
                    },
                )
                self.retain_lineage(
                    occurrence,
                    incumbent.candidate_id,
                    incumbent.candidate_id,
                    type(exc).__name__,
                    incumbent.candidate_id,
                )
                continue
            self.store.retain(candidate)
            selected = (
                *self.evaluator.evaluate(
                    incumbent,
                    panel=panel,
                    phase=phase,
                    occurrence=occurrence + "/selection/incumbent",
                ),
                *self.evaluator.evaluate(
                    candidate,
                    panel=panel,
                    phase=phase,
                    occurrence=occurrence + "/selection/candidate",
                ),
            )
            # Confirmation is always a distinct assigned set of provider calls.
            confirmed = (
                *self.evaluator.evaluate(
                    incumbent,
                    panel=confirmation,
                    phase=phase,
                    occurrence=occurrence + "/confirmation/incumbent",
                ),
                *self.evaluator.evaluate(
                    candidate,
                    panel=confirmation,
                    phase=phase,
                    occurrence=occurrence + "/confirmation/candidate",
                ),
            )
            decision = self.select(
                self.spec, incumbent, candidate, selected, confirmed, controls_pass=controls
            )
            self.retain_lineage(
                occurrence,
                incumbent.candidate_id,
                candidate.candidate_id,
                decision.reason,
                decision.selected,
            )
            self.store.record(occurrence + "/decision", asdict(decision))
            incumbent = self.store.load(decision.selected)
            evidence = tuple(r for r in confirmed if r.candidate == incumbent.candidate_id)
        self.store.record(
            name + "/final",
            {
                "candidate": incumbent.candidate_id,
                "steps": steps,
                "initial": reference.candidate_id,
            },
        )
        return incumbent
