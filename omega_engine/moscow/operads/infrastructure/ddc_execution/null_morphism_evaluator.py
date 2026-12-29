"""Unbound execution remains a typed refusal by default."""

from omega_engine_operations.domain.rop.result import Err
from omega_engine.moscow.operads.domain.ddc_execution.refusal import Refusal


class NullMorphismEvaluator:
    def is_bound(self, skill_id: str) -> bool:
        return False

    def describe(self, skill_id: str):
        return Err(Refusal("NOT_EXECUTABLE", f"No evaluator is bound for {skill_id!r}"))

    def evaluate(
        self, skill_id: str, inputs: tuple, output_hint: str | None = None, *, history=None
    ):
        return Err(Refusal("NOT_EXECUTABLE", f"No evaluator is bound for {skill_id!r}"))
