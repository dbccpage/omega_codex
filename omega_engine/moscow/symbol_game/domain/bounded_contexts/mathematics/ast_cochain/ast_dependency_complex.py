"""Dependency complex of a parsed Python source set, built by the native host.

AuthorityEffect: None.

The parser (Python's own ``ast``) stays here; the edges, triangles, boundary
matrices and exact defect weights are computed by
``omega_functional::ast_dependency_complex`` through the
``ast_dependency_complex_build`` action. Weights are exact Fractions: a layer
violation weighs 3/2 and a mutual import 1. An unbound port is the typed
refusal ``PFP_MATH_PORT_UNAVAILABLE``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, Mapping, Optional, Sequence, Tuple

from omega_engine_pfp.domain.ports.pfp_math_port import PfpMathPort, get_pfp_math_port

from .ast_models import ASTDefect
from .ast_source_parser import ParsedSourceTree

DEFAULT_LAYER_RANKS: Dict[str, int] = {
    "domain": 1,
    "use_cases": 2,
    "controllers": 3,
    "infrastructure": 4,
    "frontend": 5,
    "entrypoints": 5,
    "cli": 5,
}


@dataclass(frozen=True)
class DependencyComplex:
    modules: tuple[str, ...]
    edges: tuple[Tuple[int, int], ...]
    edge_defects: tuple[Fraction, ...]
    faces: tuple[Tuple[int, int, int], ...]
    defect_descriptions: tuple[str, ...]
    syntax_defects: tuple[ASTDefect, ...]
    d0: tuple[tuple[Fraction, ...], ...]
    d1: tuple[tuple[Fraction, ...], ...]
    omega: tuple[Fraction, ...]


def _row(values: Sequence[Any]) -> tuple[Fraction, ...]:
    return tuple(Fraction(str(value)) for value in values)


class DependencyComplexBuilder:
    """Send parsed source geometry to the native builder and decode the complex."""

    def __init__(
        self, layer_ranks: Optional[Mapping[str, int]] = None, *, port: PfpMathPort | None = None
    ):
        self.layer_ranks = dict(layer_ranks or DEFAULT_LAYER_RANKS)
        self._port = port

    def request(self, parsed: ParsedSourceTree) -> dict[str, Any]:
        return {
            "modules": list(parsed.modules),
            "imports": {module: sorted(targets) for module, targets in parsed.imports.items()},
            "syntax_defects": [
                {
                    "defect_type": defect.defect_type,
                    "source_module": defect.source_module,
                    "weight": str(Fraction(defect.weight)),
                }
                for defect in parsed.syntax_defects
            ],
            "layer_ranks": dict(self.layer_ranks),
        }

    def build(self, parsed: ParsedSourceTree) -> DependencyComplex:
        answer = (self._port or get_pfp_math_port()).build_dependency_complex(self.request(parsed))
        return DependencyComplex(
            modules=tuple(answer["modules"]),
            edges=tuple((int(u), int(v)) for u, v in answer["edges"]),
            edge_defects=_row(answer["edge_defects"]),
            faces=tuple((int(a), int(b), int(c)) for a, b, c in answer["faces"]),
            defect_descriptions=tuple(answer["defect_descriptions"]),
            syntax_defects=parsed.syntax_defects,
            d0=tuple(_row(row) for row in answer["d0"]),
            d1=tuple(_row(row) for row in answer["d1"]),
            omega=_row(answer["omega"]),
        )

    def module_layer(self, module_name: str) -> Optional[int]:
        """Layer rank of the first dotted part that has one (request shaping only)."""
        for part in module_name.split("."):
            if part in self.layer_ranks:
                return self.layer_ranks[part]
        return None

    @staticmethod
    def resolve_target_module(target_import: str, known_modules: Sequence[str]) -> Optional[str]:
        """The module an import names, as the native builder resolves it."""
        for module in known_modules:
            if (
                target_import == module
                or target_import.startswith(module + ".")
                or module.endswith("." + target_import)
            ):
                return module
        return None
