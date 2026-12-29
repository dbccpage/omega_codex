"""Token diet compiler application service.

Performs operational workflow quotienting, collapsing adjacent identical idempotent
stages while strictly preserving noncommuting stage order and emitting
formal sequential associativity witnesses.

AuthorityEffect: None
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping, Sequence
from typing import Any

from omega_engine.moscow.operads.domain.skill_garden.compilation_result import CompilationResult
from omega_engine.moscow.operads.domain.skill_garden.compilation_witness import CompilationWitness


class TokenDietCompiler:
    """Application compiler reducing operadic pipelines via operational quotienting."""

    def quotient_pipeline(self, stages: list[dict[str, Any] | Any]) -> list[dict[str, Any] | Any]:
        """Collapse adjacent identical idempotent stages while preserving sequence order.

        Rules:
            1. Empty stages list returns [].
            2. Single stage returns unmodified.
            3. Collapses stage i and i+1 if both are idempotent and are fully equal (id, checker,
               normalizer, colours, kind, prompt digest), not merely sharing an id/op_id.
            4. Preserves duplicate non-idempotent stages.
            5. Preserves non-adjacent identical stages ([A, B, A, B] remains length 4).
            6. Preserves noncommuting order ([A, B] != [B, A]).
            7. Validates adjacent port colour connectivity if present.
        """
        if not stages:
            return []

        reduced: list[dict[str, Any] | Any] = []
        for stage in stages:
            stage_id = (
                stage.get("id") or stage.get("op_id", "")
                if isinstance(stage, dict)
                else getattr(stage, "op_id", getattr(stage, "id", ""))
            )
            is_idempotent = (
                bool(stage.get("idempotent", False) or stage.get("is_idempotent", False))
                if isinstance(stage, dict)
                else bool(getattr(stage, "is_idempotent", getattr(stage, "idempotent", False)))
            )

            if reduced:
                prev = reduced[-1]
                prev_id = (
                    prev.get("id") or prev.get("op_id", "")
                    if isinstance(prev, dict)
                    else getattr(prev, "op_id", getattr(prev, "id", ""))
                )
                prev_idempotent = (
                    bool(prev.get("idempotent", False) or prev.get("is_idempotent", False))
                    if isinstance(prev, dict)
                    else bool(getattr(prev, "is_idempotent", getattr(prev, "idempotent", False)))
                )

                # Check port continuity if colours are declared
                prev_out = (
                    prev.get("output_colour") or prev.get("out_colour")
                    if isinstance(prev, dict)
                    else getattr(prev, "output_colour", getattr(prev, "out_colour", None))
                )
                curr_in = (
                    stage.get("input_colour") or stage.get("in_colour")
                    if isinstance(stage, dict)
                    else getattr(stage, "input_colour", getattr(stage, "in_colour", None))
                )
                if prev_out and curr_in and prev_out != curr_in:
                    raise ValueError(f"PORT_MISMATCH: stage output {prev_out!r} != stage input {curr_in!r}")

                # Adjacent idempotent reduction: A o A = A. Matches Rust's full-value
                # equality: a shared id with a different checker, normalizer, colours,
                # prompt digest or kind is a different operation and is not collapsed.
                # Objects without value equality compare by identity (no collapse).
                if is_idempotent and prev_idempotent and stage_id == prev_id and prev == stage:
                    continue

            reduced.append(stage)

        return reduced

    def compute_trace_digest(self, stages: Sequence[dict[str, Any] | Any]) -> str:
        """Compute deterministic SHA-256 trace digest of pipeline stages."""
        atoms: list[tuple[str, str, str, str]] = []
        for s in stages:
            if isinstance(s, dict):
                op_id = str(s.get("id") or s.get("op_id", ""))
                kind = str(s.get("kind", "op"))
                in_col = str(s.get("input_colour") or s.get("in_colour", ""))
                out_col = str(s.get("output_colour") or s.get("out_colour", ""))
            else:
                op_id = str(getattr(s, "op_id", getattr(s, "id", "")))
                kind = str(getattr(s, "kind", "op"))
                in_col = str(getattr(s, "input_colour", getattr(s, "in_colour", "")))
                out_col = str(getattr(s, "output_colour", getattr(s, "out_colour", "")))
            atoms.append((op_id, kind, in_col, out_col))

        payload = json.dumps(atoms, sort_keys=True).encode("utf-8")
        return f"sha256:{hashlib.sha256(payload).hexdigest()}"

    def compile_with_witness(
        self,
        stages: Sequence[dict[str, Any] | Any],
        *,
        holds_on: Sequence[str] = (),
        supplies_terms: Sequence[str] = (),
    ) -> CompilationResult:
        """Quotient pipeline and emit a CompilationResult with an attached associativity witness."""
        if isinstance(holds_on, (str, bytes, bytearray)) or not isinstance(holds_on, Sequence):
            raise TypeError("holds_on must be a sequence of non-empty strings")
        if any(type(t) is not str or not t.strip() for t in holds_on):
            raise ValueError("holds_on entries must be non-empty strings")
        if isinstance(supplies_terms, (str, bytes, bytearray)) or not isinstance(
            supplies_terms, Sequence
        ):
            raise TypeError("supplies_terms must be a sequence of non-empty strings")
        if any(type(t) is not str or not t.strip() for t in supplies_terms):
            raise ValueError("supplies_terms entries must be non-empty strings")
        reduced = self.quotient_pipeline(list(stages))
        raw_length = len(stages)
        reduced_length = len(reduced)
        digest = self.compute_trace_digest(reduced)

        tree_witness = None
        if reduced_length >= 3:
            try:
                from omega_engine.moscow.operads.domain.operad import (
                    ColourSignature,
                    OperationId,
                    OperationSignature,
                    TreeCompositionWitness,
                )

                def _extract_colours(st: Any) -> tuple[str, str, str]:
                    if isinstance(st, dict):
                        st_id = str(st.get("id") or st.get("op_id", "op"))
                        inc = str(st.get("input_colour") or st.get("in_colour", "Contract"))
                        outc = str(st.get("output_colour") or st.get("out_colour", "Contract"))
                    else:
                        st_id = str(getattr(st, "op_id", getattr(st, "id", "op")))
                        inc = str(getattr(st, "input_colour", getattr(st, "in_colour", "Contract")))
                        outc = str(getattr(st, "output_colour", getattr(st, "out_colour", "Contract")))
                    return st_id, inc, outc

                id_0, in_0, out_0 = _extract_colours(reduced[0])
                id_1, in_1, out_1 = _extract_colours(reduced[1])
                id_2, in_2, out_2 = _extract_colours(reduced[2])

                op0 = OperationSignature(op_id=OperationId(id_0), signature=ColourSignature(source=[in_0], target=out_0))
                op1 = OperationSignature(op_id=OperationId(id_1), signature=ColourSignature(source=[in_1], target=out_1))
                op2 = OperationSignature(op_id=OperationId(id_2), signature=ColourSignature(source=[in_2], target=out_2))
                assoc_res = TreeCompositionWitness.verify_sequential_associativity(op0, op1, op2, 0, 0)
                if assoc_res.is_ok:
                    tree_witness = assoc_res.unwrap()
            except (ImportError, ValueError, KeyError):
                tree_witness = None

        is_associative = bool(
            tree_witness is not None
            and getattr(tree_witness, "is_associative", False) is True
        )

        witness = CompilationWitness(
            raw_length=raw_length,
            reduced_length=reduced_length,
            is_associative=is_associative,
            tree_witness=tree_witness,
            trace_digest=digest,
        )

        token_cost = sum(
            int(s.get("cost_tokens", 0)) if isinstance(s, dict) else int(getattr(s, "cost_tokens", 0))
            for s in reduced
        )

        return CompilationResult(
            stages=tuple(reduced),
            witness=witness,
            token_cost=token_cost,
            trace_digest=digest,
            holds_on=tuple(holds_on),
            supplies_terms=tuple(supplies_terms),
        )

    def verify_associativity(self, h: str = "h", g: str = "g", f: str = "f") -> bool:
        """Verify formal sequential operadic associativity (h o_0 g) o_0 f == h o_0 (g o_0 f)."""
        from omega_engine.moscow.operads.domain.operad import (
            ColourSignature,
            OperationId,
            OperationSignature,
            TreeCompositionWitness,
        )

        h_op = OperationSignature(
            op_id=OperationId(str(h)),
            signature=ColourSignature(source=["Contract"], target="Contract"),
        )
        g_op = OperationSignature(
            op_id=OperationId(str(g)),
            signature=ColourSignature(source=["Contract"], target="Contract"),
        )
        f_op = OperationSignature(
            op_id=OperationId(str(f)),
            signature=ColourSignature(source=["Contract"], target="Contract"),
        )

        res = TreeCompositionWitness.verify_sequential_associativity(h_op, g_op, f_op, 0, 0)
        return bool(res.is_ok and res.unwrap().is_associative)

    def quotient_workflows(
        self,
        workflows: Mapping[str, Sequence[dict[str, Any] | Any]],
    ) -> dict[str, list[str]]:
        """Group candidate workflows into equivalence classes by canonical trace digest."""
        classes: dict[str, list[str]] = {}
        for wf_id, stages in workflows.items():
            reduced = self.quotient_pipeline(list(stages))
            digest = self.compute_trace_digest(reduced)
            classes.setdefault(digest, []).append(str(wf_id))
        return classes
