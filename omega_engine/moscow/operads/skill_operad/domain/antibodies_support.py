from __future__ import annotations

import ast
from dataclasses import dataclass
from typing import Any, Callable, List, Optional, Tuple
from .evidence import ConcreteWitness, Residual, Witness


def scan_source_for_pitfalls(source: str) -> List[ConcreteWitness]:
    from .ast_pattern_visitor import ASTPatternVisitor

    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return [
            ConcreteWitness(
                kind="SYNTAX_ERROR",
                description=f"Source syntax error: {exc}",
                location=f"line {exc.lineno}",
            )
        ]
    visitor = ASTPatternVisitor()
    visitor.visit(tree)
    return visitor.witnesses


def make_ast_pattern_antibody(name: str = "ASTStaticAntiPatternAntibody") -> AntiMorphism:
    from .anti_morphism import AntiMorphism

    def killer(candidate: object, context: object = None) -> Optional[Witness]:
        source = candidate if isinstance(candidate, str) else str(candidate)
        witnesses = scan_source_for_pitfalls(source)
        return witnesses[0] if witnesses else None

    return AntiMorphism(name=name, source_colors=("Code",), killer=killer)


def pullback_antibody(op: Any, antibody: AntiMorphism, name: Optional[str] = None) -> AntiMorphism:
    from .anti_morphism import AntiMorphism

    pb_name = name or f"pullback({getattr(op, 'name', 'op')}* {antibody.name})"

    def killer(candidate_args: object, context: object = None) -> Optional[Witness]:
        try:
            if isinstance(candidate_args, tuple) and hasattr(op, "arity") and (op.arity > 1):
                output, _ = op(*candidate_args)
            else:
                output, _ = op(candidate_args)
        except Exception as exc:
            return ConcreteWitness(
                kind="PULLBACK_EXECUTION_CRASH",
                description=f"Forward operation {getattr(op, 'name', 'op')} raised during pullback: {exc}",
            )
        witness, _ = antibody.apply(output, context)
        return witness

    return AntiMorphism(
        name=pb_name, source_colors=getattr(op, "source_colors", ("Code",)), killer=killer
    )


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .anti_morphism import AntiMorphism
