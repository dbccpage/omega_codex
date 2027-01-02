"""
--- yaml
title: categorical
file_name: categorical.py
file_location: ~/anomalon/anomalon_kernel/courage/bridges/categorical.py
status: Diamond
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Categorical routing types and classification. Contains domain enums,
  operation types, problem signatures, kernel lambda registry, and
  the CategoricalClassifier. Split from bridge.py.
content_hash: 7b85c5db67d1f25b89be0cb01ce2db5908d373fc4b4d57946ac9b536c602994f
version: 1
---
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
from enum import Enum
from typing import Any, List

from anomalon_kernel.infrastructure.logging import get_logger

_log = get_logger(__name__)


class CategoricalDomain(str, Enum):
    LOGIC_CATEGORICAL = "logic_categorical"
    PHYSICS_CLASSICAL = "physics_classical"
    PHYSICS_QUANTUM = "physics_quantum"
    INFORMATION_THEORY = "information_theory"
    SOFTWARE_ENGINEERING = "software_engineering"


class CategoricalOp(str, Enum):
    SHEAF = "sheaf"
    KAN_EXTENSION = "kan_extension"
    DECOHERENCE = "decoherence"
    ADJUNCTION = "adjunction"
    PRESHEAF = "presheaf"
    LIMIT = "limit"
    COLIMIT = "colimit"
    YONEDA = "yoneda"


class Tier(Enum):
    ZERO = 0
    ONE = 1
    TWO = 2
    THREE = 3


@dataclass
class OmegaGeometry:
    """Topological properties of a problem space."""
    morphism_type: str
    prompt_class: str
    entropy: float
    coherence: float
    decidability: float
    cost: float
    novelty: float
    intent_clarity: float
    hostility: float

    def is_well_posed(self) -> bool:
        return self.decidability > 0.7 and self.intent_clarity > 0.8

    def to_dict(self) -> dict:
        return asdict(self)


@dataclass
class CategoricalSignature:
    """Algebraic signature of a problem."""
    required_ops: List[CategoricalOp]
    domains: List[CategoricalDomain]
    keywords: List[str]
    confidence: float
    kernel_refs: List[str] = field(default_factory=list)
    min_tier: Any = Tier.ZERO
    is_cross_domain: bool = False

    def to_dict(self) -> dict:
        data = asdict(self)
        data["required_ops"] = [op.value for op in self.required_ops]
        return data


KERNEL_LAMBDA_REGISTRY = {
    CategoricalOp.LIMIT: {
        "lambda_id": "KERNEL-1",
        "module": "anomalon_kernel.machinery.lambdas.k1_invariant",
    },
    CategoricalOp.YONEDA: {
        "lambda_id": "KERNEL-7",
        "module": "anomalon_kernel.machinery.lambdas.k7_representation",
    },
    CategoricalOp.COLIMIT: {
        "lambda_id": "KERNEL-15",
        "module": "anomalon_kernel.domain.rules.k15_fusion",
    },
    CategoricalOp.SHEAF: {
        "lambda_id": "M5",
        "module": "anomalon_kernel.domain.rules.m5_coherence",
    },
}


class KernelRouter:
    @staticmethod
    def get_kernel_anchors(sig: CategoricalSignature) -> dict:
        anchors = {"modules": [], "lambda_ids": []}
        for op in sig.required_ops:
            if op in KERNEL_LAMBDA_REGISTRY:
                entry = KERNEL_LAMBDA_REGISTRY[op]
                if entry["module"] not in anchors["modules"]:
                    anchors["modules"].append(entry["module"])
                    anchors["lambda_ids"].append(entry["lambda_id"])
        return anchors


class CategoricalClassifier:
    @staticmethod
    def classify(problem: str):
        """Bridges Omega Layer to Machinery Layer."""
        try:
            from anomalon_kernel.infrastructure.router.categorical_router import get_router
            router = get_router()
            signature = router.route(problem)
            if not signature:
                return CategoricalSignature(
                    required_ops=[CategoricalOp.SHEAF],
                    domains=[CategoricalDomain.SOFTWARE_ENGINEERING],
                    keywords=[], confidence=0.1,
                )
            required_ops = [CategoricalOp.SHEAF]
            te = signature.theoretic_equivalent
            if "Morphism" in te:
                required_ops = [CategoricalOp.YONEDA, CategoricalOp.KAN_EXTENSION]
            elif "Commutative" in te:
                required_ops = [CategoricalOp.LIMIT, CategoricalOp.COLIMIT]
            elif "Minimize" in te:
                required_ops = [CategoricalOp.ADJUNCTION]
            elif "Cohomology" in te:
                required_ops = [CategoricalOp.SHEAF, CategoricalOp.DECOHERENCE]
            return CategoricalSignature(
                required_ops=required_ops,
                domains=[CategoricalDomain.LOGIC_CATEGORICAL],
                keywords=signature.source_concept.split(),
                confidence=signature.score,
            )
        except Exception as e:
            _log.warning("categorical_classify_failed: %s", e)
            return None
