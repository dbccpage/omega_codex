"""Checkable architecture metadata; this module executes no mathematical solver.

Source-byte commitments, nominal typing, finite tree shape and declaration
bindings are validated. Success never verifies a theorem, a signature, density
positivity, channel laws, DPO confluence, or native runtime acceptance.
AuthorityEffect: None.
"""

from __future__ import annotations

import json

from .spec_models._types import (
    DENSITY_OWNER,
    DPO_OBLIGATIONS,
    DPO_OWNER,
    Digest,
    Identifier,
    Natural,
    Positive,
    RationalToken,
    _artifact_references,
    _canonical_rational,
    _require_owner_source,
    _unique,
    _unique_json_object,
)
from .spec_models.specification_metadata import SpecificationMetadata
from .spec_models.artifact_ref import ArtifactRef
from .spec_models.source_document import SourceDocument
from .spec_models.source_byte_span import SourceByteSpan
from .spec_models.nominal_colour import NominalColour
from .spec_models.bound_obligation import BoundObligation
from .spec_models.congruence_ideal import CongruenceIdeal
from .spec_models.operator_signature import OperatorSignature
from .spec_models.leaf_node import LeafNode
from .spec_models.graft_node import GraftNode
from .spec_models.null_tree_node import NullTreeNode
from .spec_models.graft_tree import GraftTree, TreeNode
from .spec_models.dpo_declaration import DPODeclaration
from .spec_models.tensor_factor import TensorFactor
from .spec_models.finite_fiber import FiniteFiber
from .spec_models.epistemic_bundle_declaration import EpistemicBundleDeclaration
from .spec_models.density_declaration import DensityDeclaration
from .spec_models.partial_trace_rg_step import PartialTraceRGStep
from .spec_models.receipt_common import ReceiptCommon
from .spec_models.unsigned_benchmark_receipt_metadata import UnsignedBenchmarkReceiptMetadata
from .spec_models.signed_receipt_metadata import SignedReceiptMetadata
from .spec_models.architecture_spec import ArchitectureSpec, ReceiptMetadata, _check_tree


def parse_architecture_json(raw: str | bytes) -> ArchitectureSpec:
    """Parse UTF-8 JSON without duplicate-key loss, then validate metadata only."""
    text = raw.decode("utf-8") if isinstance(raw, bytes) else raw
    value = json.loads(text, object_pairs_hook=_unique_json_object)
    return ArchitectureSpec.model_validate_json(
        json.dumps(value, ensure_ascii=False, allow_nan=False)
    )
