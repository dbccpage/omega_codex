from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml
from .operad_morphism import OperadMorphism
from .operad_spec import OperadSpec
from .operadic_bimodule import OperadicBimodule


@dataclass
class OperadicEcology:
    """The operadic ecology E = ({O_alpha}, {phi_alpha_beta}, {B_alpha_beta}, K)."""

    operads: Dict[str, OperadSpec] = field(default_factory=dict)
    morphisms: Dict[str, OperadMorphism] = field(default_factory=dict)
    bimodules: Dict[str, OperadicBimodule] = field(default_factory=dict)
    global_ideals: List[str] = field(default_factory=list)

    def register_operad(self, spec: OperadSpec) -> None:
        spec.validate_internal_coherence()
        self.operads[spec.id] = spec

    def register_morphism(self, morph: OperadMorphism) -> Receipt:
        from .operad_management_error import OperadManagementError

        source = self.operads.get(morph.source_id)
        target = self.operads.get(morph.target_id)
        if not source:
            raise OperadManagementError(f"Morphism source operad '{morph.source_id}' not found")
        if not target:
            raise OperadManagementError(f"Morphism target operad '{morph.target_id}' not found")
        receipt = morph.verify(source, target)
        if receipt.is_pass:
            self.morphisms[morph.id] = morph
        return receipt

    def register_bimodule(self, bim: OperadicBimodule) -> None:
        from .operad_management_error import OperadManagementError

        if bim.left_operad_id not in self.operads:
            raise OperadManagementError(f"Bimodule left operad '{bim.left_operad_id}' not found")
        if bim.right_operad_id not in self.operads:
            raise OperadManagementError(f"Bimodule right operad '{bim.right_operad_id}' not found")
        self.bimodules[bim.id] = bim

    def check_embedding(self, sub_id: str, super_id: str) -> bool:
        """Checks if O_sub embeds into O_super via an admitted morphism."""
        for m in self.morphisms.values():
            if m.source_id == sub_id and m.target_id == super_id:
                receipt = m.verify(self.operads[sub_id], self.operads[super_id])
                if receipt.is_pass:
                    return True
        return False

    def translate_witness(self, witness: Dict[str, Any], morphism_id: str) -> Dict[str, Any]:
        """Translates a typed witness across an admitted morphism."""
        from .operad_management_error import OperadManagementError

        morph = self.morphisms.get(morphism_id)
        if not morph:
            raise OperadManagementError(f"Morphism '{morphism_id}' not registered in ecology")
        translated_types = {}
        for k, v in witness.get("types", {}).items():
            translated_types[k] = morph.colour_map.get(v, v)
        return {
            "source_morphism": morphism_id,
            "original_witness": witness,
            "translated_types": translated_types,
            "status": "TRANSLATED",
        }

    def execute(self, operation_id: str, *inputs: object) -> dict:
        """Ecology declarations are not executors; never turn registration into work."""
        return {
            "status": "REFUSED",
            "code": "NOT_EXECUTABLE",
            "operation_id": operation_id,
            "authority_effect": "None",
            "message": "Meta-operation has no bound runtime executor",
        }

    @classmethod
    def load_from_dict(cls, data: Dict[str, Any]) -> "OperadicEcology":
        """Builds an OperadicEcology from a HOMC-v1 compliant dict."""
        from .obstruction_class import ObstructionClass
        from .operad_morphism import OperadMorphism
        from .operad_spec import OperadSpec
        from .operadic_bimodule import OperadicBimodule

        eco = cls()
        eco_data = data.get("ecology", {})
        for op in eco_data.get("operads", []):
            colours = set(op.get("colours", []))
            gens: Dict[str, Tuple[Tuple[str, ...], str]] = {}
            for g in op.get("generators", []):
                gens[g["name"]] = (tuple(g["inputs"]), g["output"])
            obs_classes: List[ObstructionClass] = []
            for ob in op.get("obstruction_classes", []):
                deg = ob.get("degree", ob.get("class", 0))
                if isinstance(deg, str) and deg.startswith("H^"):
                    deg = int(deg[2:])
                obs_classes.append(
                    ObstructionClass(
                        degree=int(deg),
                        antibody_id=ob.get("antibody", ""),
                        description=ob.get("description", ""),
                    )
                )
            spec = OperadSpec(
                id=op["id"],
                domain=op.get("domain", ""),
                colours=colours,
                generators=gens,
                ideals=op.get("ideal", op.get("ideals", [])),
                enrichment=op.get("enrichment", "Receipt"),
                lineage=op.get("lineage", {}),
                obstruction_classes=obs_classes,
            )
            eco.register_operad(spec)
        for m in eco_data.get("morphisms", []):
            morph = OperadMorphism(
                id=m["id"],
                source_id=m["source"],
                target_id=m["target"],
                colour_map=m.get("colour_map", {}),
                generator_map=m.get("generator_map", {}),
                ideal_map=m.get("ideal_map", {}),
            )
            eco.register_morphism(morph)
        for b in eco_data.get("bimodules", []):
            bim = OperadicBimodule(
                id=b["id"],
                left_operad_id=b["left"],
                right_operad_id=b["right"],
                carrier_types=tuple(b.get("carrier_types", [])),
                actions=b.get("actions", []),
            )
            eco.register_bimodule(bim)
        return eco

    @classmethod
    def load_from_yaml(cls, path_or_str: str | Path) -> "OperadicEcology":
        """Loads and parses a HOMC-v1 YAML file or raw string."""
        p = Path(path_or_str)
        if p.exists() and p.is_file():
            content = p.read_text(encoding="utf-8")
        else:
            content = str(path_or_str)
        data = yaml.safe_load(content)
        return cls.load_from_dict(data)


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .receipt import Receipt
