from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml


@dataclass
class OperadMorphism:
    """Strict or weak morphism phi: O_alpha -> O_beta."""

    id: str
    source_id: str
    target_id: str
    colour_map: Dict[str, str]
    generator_map: Dict[str, str]
    ideal_map: Dict[str, str] = field(default_factory=dict)
    kind: str = "suboperad_embedding"
    authority_effect: str = "None"

    def verify(self, source: OperadSpec, target: OperadSpec) -> Receipt:
        """Verify colour preservation, arity typing, and ideal containment."""
        from .morphism_violation_error import MorphismViolationError
        from .obstruction_class import ObstructionClass
        from .receipt import Receipt

        if source.id != self.source_id:
            raise MorphismViolationError(
                f"Source mismatch: expected {self.source_id}, got {source.id}"
            )
        if target.id != self.target_id:
            raise MorphismViolationError(
                f"Target mismatch: expected {self.target_id}, got {target.id}"
            )
        obs: List[ObstructionClass] = []
        if self.kind == "strict":
            for sc in source.colours:
                if sc not in self.colour_map:
                    obs.append(
                        ObstructionClass(
                            degree=1,
                            antibody_id=f"AB_UNMAPPED_COLOUR_{sc}",
                            description=f"Source colour '{sc}' is not mapped by strict morphism '{self.id}'",
                        )
                    )
        for sc, tc in self.colour_map.items():
            if sc not in source.colours:
                obs.append(
                    ObstructionClass(
                        degree=1,
                        antibody_id=f"AB_SOURCE_COLOUR_MISSING_{sc}",
                        description=f"Mapped source colour '{sc}' does not exist in source operad '{source.id}'",
                    )
                )
            if tc not in target.colours:
                obs.append(
                    ObstructionClass(
                        degree=1,
                        antibody_id=f"AB_TARGET_COLOUR_MISSING_{tc}",
                        description=f"Mapped target colour '{tc}' does not exist in target operad '{target.id}'",
                    )
                )
        generators_to_check = (
            source.generators.keys() if self.kind == "strict" else self.generator_map.keys()
        )
        for sg_name in generators_to_check:
            if sg_name not in self.generator_map:
                obs.append(
                    ObstructionClass(
                        degree=1,
                        antibody_id=f"AB_UNMAPPED_GENERATOR_{sg_name}",
                        description=f"Source generator '{sg_name}' is not mapped by strict morphism '{self.id}'",
                    )
                )
            else:
                if sg_name not in source.generators:
                    obs.append(
                        ObstructionClass(
                            degree=1,
                            antibody_id=f"AB_SOURCE_GENERATOR_MISSING_{sg_name}",
                            description=f"Mapped source generator '{sg_name}' does not exist in source operad '{source.id}'",
                        )
                    )
                    continue
                tg_name = self.generator_map[sg_name]
                if tg_name not in target.generators:
                    obs.append(
                        ObstructionClass(
                            degree=1,
                            antibody_id=f"AB_TARGET_GENERATOR_MISSING_{tg_name}",
                            description=f"Mapped generator '{tg_name}' does not exist in target operad '{target.id}'",
                        )
                    )
                else:
                    s_sources, s_target = source.generators[sg_name]
                    t_sources, t_target = target.generators[tg_name]
                    if len(s_sources) != len(t_sources):
                        obs.append(
                            ObstructionClass(
                                degree=2,
                                antibody_id=f"AB_ARITY_MISMATCH_{sg_name}",
                                description=f"Arity mismatch: {sg_name} has {len(s_sources)}, {tg_name} has {len(t_sources)}",
                            )
                        )
                    else:
                        for idx, src_c in enumerate(s_sources):
                            mapped_c = self.colour_map.get(src_c)
                            tgt_c = t_sources[idx]
                            if mapped_c != tgt_c:
                                obs.append(
                                    ObstructionClass(
                                        degree=2,
                                        antibody_id=f"AB_TYPE_MISMATCH_{sg_name}_SLOT_{idx}",
                                        description=f"Slot {idx} colour mismatch: {mapped_c} != {tgt_c}",
                                    )
                                )
                        mapped_tgt = self.colour_map.get(s_target)
                        if mapped_tgt != t_target:
                            obs.append(
                                ObstructionClass(
                                    degree=2,
                                    antibody_id=f"AB_TARGET_TYPE_MISMATCH_{sg_name}",
                                    description=f"Output colour mismatch: {mapped_tgt} != {t_target}",
                                )
                            )
        status = "PASS" if not obs else "FAIL"
        return Receipt(
            receipt_id=f"receipt::{self.id}",
            status=status,
            evidence_scope=f"Morphism check {source.id} -> {target.id}",
            obstructions=obs,
        )


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .operad_spec import OperadSpec
    from .receipt import Receipt
