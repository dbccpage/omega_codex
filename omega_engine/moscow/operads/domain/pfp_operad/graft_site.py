from __future__ import annotations
import enum

@enum.unique
class GraftSite(str, enum.Enum):
    """The 3 canonical planar tree grafting sites for anti-skill binding.

    - VERTEX: V-graft evaluating a single generator f in O^+ (local defect, pre-generation).
    - EDGE: E-graft evaluating partial composition seam f circle_i g (boundary type escalation, seam).
    - TREE: T-graft evaluating entire planar tree T in Trees(O) (circular dependencies, post-AST).
    """

    VERTEX = "VERTEX"
    EDGE = "EDGE"
    TREE = "TREE"

    @property
    def is_vertex(self) -> bool:
        return self is GraftSite.VERTEX

    @property
    def is_edge(self) -> bool:
        return self is GraftSite.EDGE

    @property
    def is_tree(self) -> bool:
        return self is GraftSite.TREE

