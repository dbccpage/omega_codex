from __future__ import annotations
import json
from dataclasses import dataclass
from itertools import permutations
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

try:
    from .domain.errors import DomainError
    from omega_engine_operations.domain.rop.result import Err, Ok, Result
except (ImportError, ValueError):
    from omega_engine.moscow.operads.skill_operad.domain.errors import DomainError
    from omega_engine_operations.domain.rop.result import Err, Ok, Result
try:
    from .domain.planar import (
        ArgumentCountError,
        ArityMismatch,
        ColorMismatch,
        ColoredOp,
        OperadError,
        _is_pure_identity,
        formal_compose,
        identity,
        nullary,
        receipt_to_residual,
        Term,
    )
    from .domain.evidence import EMPTY, Residual, Witness
    from .domain.antibodies import AntiMorphism
except (ImportError, ValueError):
    from omega_engine.moscow.operads.skill_operad.domain.planar import (
        ArgumentCountError,
        ArityMismatch,
        ColorMismatch,
        ColoredOp,
        OperadError,
        _is_pure_identity,
        formal_compose,
        identity,
        nullary,
        receipt_to_residual,
        Term,
    )
    from omega_engine.moscow.operads.skill_operad.domain.evidence import EMPTY, Residual, Witness
    from omega_engine.moscow.operads.skill_operad.domain.antibodies import AntiMorphism
from .coloured_operad_support import (
    Color,
    _assert_raises,
    _run_tests,
    make_apply_contract,
    make_binary_merge,
    make_principal_developer,
    make_tester,
    make_type_strengthen,
)


class ColouredOperad:
    """
    Finite coloured (non-symmetric) multicategory registry.

    Maintains:
      - Canonical sort colours
      - Declared operations (skills)
      - Partial composition lookup table (o_i)
      - Identity unit operations per colour
      - Optional symmetric group permutations (unused by current skills)
      - Refusal audit log

    Naming note: this is a coloured planar multicategory / non-symmetric operad
    fragment. No skill is currently equivariant; "symmetric operad" language in
    older docstrings is aspirational.
    """

    def __init__(self, name: str = "SkillOperad") -> None:
        from .colour import Colour
        from .composition_key import CompositionKey
        from .ill_typed_composition_refusal import IllTypedCompositionRefusal
        from .operation import Operation

        self.name = name
        self.colours: Dict[str, Colour] = {}
        self.operations: Dict[str, Operation] = {}
        self.composition: Dict[CompositionKey, str] = {}
        self.identities: Dict[str, str] = {}
        self.sym: Dict[str, Dict[Tuple[int, ...], str]] = {}
        self.refusals: List[IllTypedCompositionRefusal] = []

    def add_colour(self, name: str) -> Colour:
        from .colour import Colour
        from .operation import Operation

        if not isinstance(name, str) or not name.strip():
            raise ValueError("colour name must be a non-empty string")
        if name not in self.colours:
            c = Colour(name)
            self.colours[name] = c
            id_name = f"id_{name}"
            self.operations[id_name] = Operation(
                id=id_name,
                name=f"Identity/{name}",
                source=[c],
                target=c,
                equivariant=True,
                residual_effect="exact",
            )
            self.identities[name] = id_name
        return self.colours[name]

    def add_operation(
        self,
        op_id: str,
        name: str,
        source_colours: List[str],
        target_colour: str,
        equivariant: bool = False,
        residual_effect: str = "unknown",
        impl: Optional[Callable[..., Any]] = None,
    ) -> Operation:
        """Adds or verifies an operation in the registry with strict idempotency."""
        from .operation import Operation

        if not isinstance(op_id, str) or not op_id.strip():
            raise ValueError("operation id must be a non-empty string")
        if not isinstance(name, str) or not name.strip():
            raise ValueError("operation name must be a non-empty string")
        for c in source_colours + [target_colour]:
            self.add_colour(c)
        src = [self.colours[c] for c in source_colours]
        tgt = self.colours[target_colour]
        existing = self.operations.get(op_id)
        if existing is not None:
            same_signature = (
                existing.name == name
                and existing.source == src
                and (existing.target == tgt)
                and (existing.equivariant == equivariant)
                and (existing.residual_effect == residual_effect)
                and (existing.impl is impl)
            )
            if same_signature:
                return existing
            raise ValueError(f"operation id {op_id!r} already has a different declaration")
        op = Operation(
            id=op_id,
            name=name,
            source=src,
            target=tgt,
            equivariant=equivariant,
            residual_effect=residual_effect,
            impl=impl,
        )
        self.operations[op_id] = op
        return op

    def add_composition(
        self, outer: str, slot: int, inner: str, result: str
    ) -> Result[None, DomainError]:
        """
        Registers partial composition outer o_slot inner = result.
        Performs strict sort type-checking on insertion and returns an ROP Result.
        """
        from .composition_key import CompositionKey
        from .ill_typed_composition_refusal import IllTypedCompositionRefusal

        if outer not in self.operations or inner not in self.operations:
            err = DomainError(
                "UNKNOWN_OPERATION", f"Unknown operation: outer='{outer}' or inner='{inner}'"
            )
            return Err(err)
        o = self.operations[outer]
        i = self.operations[inner]
        if slot < 0 or slot >= o.arity:
            err = DomainError(
                "SLOT_OUT_OF_RANGE", f"slot {slot} out of range for arity {o.arity} of '{outer}'"
            )
            return Err(err)
        if i.target != o.source[slot]:
            refusal = IllTypedCompositionRefusal(
                outer=outer,
                slot=slot,
                inner=inner,
                target_colour=i.target.name,
                source_colour=o.source[slot].name,
                message=f"IllTypedComposition: {i.target.name} != {o.source[slot].name} at slot {slot}",
            )
            self.refusals.append(refusal)
            err = DomainError("ILL_TYPED_COMPOSITION", refusal.message)
            return Err(err)
        key = CompositionKey(outer, slot, inner)
        prior = self.composition.get(key)
        if prior is not None and prior != result:
            return Err(
                DomainError("COMPOSITION_DRIFT", f"composition {key} is already bound to {prior!r}")
            )
        expected_source = o.source[:slot] + i.source + o.source[slot + 1 :]
        if result not in self.operations:
            self.add_operation(
                result,
                name=f"({outer}∘{slot}{inner})",
                source_colours=[c.name for c in expected_source],
                target_colour=o.target.name,
                residual_effect="unknown",
            )
        else:
            declared_result = self.operations[result]
            if declared_result.source != expected_source or declared_result.target != o.target:
                return Err(
                    DomainError(
                        "RESULT_SIGNATURE_MISMATCH",
                        f"result {result!r} does not have the composite signature",
                    )
                )
        self.composition[key] = result
        return Ok(None)

    def compose(self, outer: str, slot: int, inner: str) -> Optional[str]:
        from .composition_key import CompositionKey

        return self.composition.get(CompositionKey(outer, slot, inner))

    def left_unit(self, op_id: str) -> bool:
        """id_T o_0 K = K"""
        op = self.operations[op_id]
        id_t = self.identities[op.target.name]
        return self.compose(id_t, 0, op_id) == op_id

    def right_unit(self, op_id: str, slot: int) -> bool:
        """K o_slot id_Ti = K"""
        op = self.operations[op_id]
        id_s = self.identities[op.source[slot].name]
        return self.compose(op_id, slot, id_s) == op_id

    def ensure_units(self) -> None:
        """Registers canonical left and right unit compositions across all operations."""
        from .composition_key import CompositionKey

        for op in list(self.operations.values()):
            for i, c in enumerate(op.source):
                id_c = self.identities[c.name]
                key = CompositionKey(op.id, i, id_c)
                if key not in self.composition:
                    self.composition[key] = op.id
            id_t = self.identities[op.target.name]
            key = CompositionKey(id_t, 0, op.id)
            if key not in self.composition:
                self.composition[key] = op.id

    def permute(self, op_id: str, perm: Tuple[int, ...]) -> Optional[str]:
        op = self.operations.get(op_id)
        if op is None or sorted(perm) != list(range(op.arity)):
            return None
        if perm == tuple(range(op.arity)):
            return op_id
        if not op.equivariant:
            return None
        memo = self.sym.setdefault(op_id, {})
        if perm in memo:
            return memo[perm]
        new_src = [op.source[i] for i in perm]
        new_id = f"{op_id}_p{''.join(map(str, perm))}"
        if new_id not in self.operations:
            self.add_operation(
                new_id,
                name=f"{op.name}[perm]",
                source_colours=[c.name for c in new_src],
                target_colour=op.target.name,
                equivariant=True,
                residual_effect=op.residual_effect,
                impl=op.impl,
            )
        memo[perm] = new_id
        return new_id

    def ensure_symmetric_closure(self) -> None:
        for op_id, op in list(self.operations.items()):
            if op.equivariant and op.arity > 1:
                for p in permutations(range(op.arity)):
                    self.permute(op_id, p)

    def validate_types(self) -> List[str]:
        errs = []
        for key, res_id in self.composition.items():
            o = self.operations.get(key.outer)
            i = self.operations.get(key.inner)
            r = self.operations.get(res_id)
            if not o or not i or (not r):
                errs.append(f"Missing op in {key}")
                continue
            if key.slot >= o.arity:
                errs.append(f"Bad slot {key}")
                continue
            if i.target != o.source[key.slot]:
                errs.append(f"Type mismatch {key}")
            expected_src = o.source[: key.slot] + i.source + o.source[key.slot + 1 :]
            if r.source != expected_src or r.target != o.target:
                errs.append(f"Signature mismatch for result {res_id}")
        return errs

    def validate_units(self) -> List[str]:
        """Check stored unit-table entries without creating or repairing them.

        This is declaration consistency, not evidence about executor values.
        See unit_law_evidence for the explicit evidence ceiling.
        """
        errs = []
        for op in self.operations.values():
            for i in range(op.arity):
                if not self.right_unit(op.id, i):
                    errs.append(f"Right unit fail {op.id} slot {i}")
            if not self.left_unit(op.id):
                errs.append(f"Left unit fail {op.id}")
        return errs

    def unit_law_evidence(self) -> dict:
        """No symbolic lookup table certifies the implementations it names."""
        return {
            "status": "UNAVAILABLE",
            "reason": "Symbolic table entries do not bind evaluated input/output witnesses",
            "scope": "declaration-table consistency only",
            "authority_effect": "None",
        }

    def validate_all(self) -> List[str]:
        return self.validate_types() + self.validate_units()

    def slice(self, name: str, allowed_ops: List[str]) -> AgentSlice:
        from .agent_slice import AgentSlice

        for op_id in allowed_ops:
            if op_id not in self.operations:
                raise KeyError(f"Unknown skill {op_id} in agent slice {name}")
        return AgentSlice(name, self, set(allowed_ops))

    def to_signature_dict(self) -> dict:
        return {
            "name": self.name,
            "colours": list(self.colours.keys()),
            "operations": [
                {
                    "skill_id": op.id,
                    "name": op.name,
                    "arity": op.arity,
                    "source_colours": [c.name for c in op.source],
                    "target_colour": op.target.name,
                    "equivariant": op.equivariant,
                    "residual_effect": op.residual_effect,
                }
                for op in self.operations.values()
                if not op.id.startswith("id_")
            ],
            "identities": self.identities,
            "compositions": [
                {"outer": k.outer, "slot": k.slot, "inner": k.inner, "result": v}
                for k, v in self.composition.items()
            ],
            "refusals": [
                {
                    "outer": r.outer,
                    "slot": r.slot,
                    "inner": r.inner,
                    "target_colour": r.target_colour,
                    "source_colour": r.source_colour,
                    "message": r.message,
                }
                for r in self.refusals
            ],
        }

    def dump_signature(self, path: str) -> None:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(self.to_signature_dict(), f, indent=2)


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .agent_slice import AgentSlice
    from .colour import Colour
    from .operation import Operation
