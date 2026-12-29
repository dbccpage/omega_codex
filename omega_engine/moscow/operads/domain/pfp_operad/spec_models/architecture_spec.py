from __future__ import annotations
from typing import Annotated, Literal, Self
from ._types import (
    DENSITY_OWNER,
    DPO_OBLIGATIONS,
    DPO_OWNER,
    BaseModel,
    ConfigDict,
    Digest,
    Field,
    Identifier,
    Natural,
    Positive,
    RationalToken,
    StrictInt,
    StrictStr,
    _artifact_references,
    _canonical_rational,
    _require_owner_source,
    _unique,
    _unique_json_object,
    hashlib,
    model_validator,
)
from .specification_metadata import SpecificationMetadata
from .artifact_ref import ArtifactRef
from .source_document import SourceDocument
from .source_byte_span import SourceByteSpan
from .nominal_colour import NominalColour
from .bound_obligation import BoundObligation
from .congruence_ideal import CongruenceIdeal
from .operator_signature import OperatorSignature
from .leaf_node import LeafNode
from .graft_node import GraftNode
from .null_tree_node import NullTreeNode
from .graft_tree import GraftTree, TreeNode
from .dpo_declaration import DPODeclaration
from .tensor_factor import TensorFactor
from .finite_fiber import FiniteFiber
from .epistemic_bundle_declaration import EpistemicBundleDeclaration
from .density_declaration import DensityDeclaration
from .partial_trace_rg_step import PartialTraceRGStep
from .receipt_common import ReceiptCommon
from .unsigned_benchmark_receipt_metadata import UnsignedBenchmarkReceiptMetadata
from .signed_receipt_metadata import SignedReceiptMetadata

ReceiptMetadata = Annotated[
    UnsignedBenchmarkReceiptMetadata | SignedReceiptMetadata, Field(discriminator="kind")
]


def _check_tree(tree: GraftTree, spans: dict, colours: dict, operators: dict) -> None:
    seen: dict[str, str] = {}
    consumed: set[str] = set()
    for node in tree.nodes:
        if node.node_id in seen:
            raise ValueError("duplicate tree node")
        if isinstance(node, LeafNode):
            if node.span_id not in spans or node.colour != spans[node.span_id].colour:
                raise ValueError("leaf span/colour binding mismatch")
            colour = node.colour
        elif isinstance(node, NullTreeNode):
            if len(tree.nodes) != 1:
                raise ValueError("typed NullTree is a standalone failed term")
            colour = node.colour
        else:
            operator = operators.get(node.operator_id)
            if operator is None or len(node.children) != len(operator.input_colours):
                raise ValueError("unknown operator or graft arity mismatch")
            if sorted(node.input_permutation) != list(range(len(node.children))):
                raise ValueError("input permutation must be a bijection on all slots")
            if len(set(node.children)) != len(node.children) or any(
                child in consumed for child in node.children
            ):
                raise ValueError("tree nodes cannot be reused")
            if any(child not in seen for child in node.children):
                raise ValueError("children must precede their parent in topological order")
            if any(
                seen[node.children[node.input_permutation[slot]]] != expected
                for slot, expected in enumerate(operator.input_colours)
            ):
                raise ValueError("graft nominal input colour mismatch")
            consumed.update(node.children)
            colour = operator.output_colour
        if colour not in colours:
            raise ValueError("tree uses an undeclared nominal colour")
        seen[node.node_id] = colour
    if tree.root != tree.nodes[-1].node_id or consumed != set(seen) - {tree.root}:
        raise ValueError("tree must have one connected final root and no unused nodes")
    if seen[tree.root] != tree.expected_output_colour:
        raise ValueError("tree output colour mismatch")

class ArchitectureSpec(SpecificationMetadata):
    schema_version: Literal["oepfp.operad-architecture.metadata.v1"]
    spec_id: Identifier
    authority_effect: Literal["None"] = "None"
    validation_effect: Literal[
        "source_bindings_and_metadata_only_no_theorem_signature_psd_confluence_or_runtime_acceptance"
    ] = "source_bindings_and_metadata_only_no_theorem_signature_psd_confluence_or_runtime_acceptance"
    artifacts: Annotated[tuple[ArtifactRef, ...], Field(min_length=1, max_length=512)]
    sources: Annotated[tuple[SourceDocument, ...], Field(min_length=1, max_length=64)]
    spans: Annotated[tuple[SourceByteSpan, ...], Field(min_length=1, max_length=256)]
    colours: Annotated[tuple[NominalColour, ...], Field(min_length=1, max_length=64)]
    ideals: Annotated[tuple[CongruenceIdeal, ...], Field(max_length=64)]
    operators: Annotated[tuple[OperatorSignature, ...], Field(min_length=1, max_length=128)]
    trees: Annotated[tuple[GraftTree, ...], Field(min_length=1, max_length=64)]
    dpo_declarations: Annotated[tuple[DPODeclaration, ...], Field(max_length=32)]
    fibers: Annotated[tuple[FiniteFiber, ...], Field(max_length=64)]
    bundles: Annotated[tuple[EpistemicBundleDeclaration, ...], Field(max_length=64)]
    densities: Annotated[tuple[DensityDeclaration, ...], Field(max_length=64)]
    rg_steps: Annotated[tuple[PartialTraceRGStep, ...], Field(max_length=64)]
    receipts: Annotated[tuple[ReceiptMetadata, ...], Field(min_length=1, max_length=64)]

    @model_validator(mode="after")
    def check_finite_declaration_bindings(self) -> Self:
        artifacts = _unique(self.artifacts, "artifact_id")
        missing = set(_artifact_references(self)) - artifacts.keys()
        if missing:
            raise ValueError(f"unknown artifact references: {sorted(missing)}")
        sources = _unique(self.sources, "source_id")
        spans = _unique(self.spans, "span_id")
        colours = _unique(self.colours, "colour_id")
        ideals = _unique(self.ideals, "ideal_id")
        operators = _unique(self.operators, "operator_id")
        _unique(self.trees, "tree_id")
        _unique(self.dpo_declarations, "declaration_id")
        _unique(self.rg_steps, "step_id")
        _unique(self.receipts, "receipt_id")
        for source in sources.values():
            encoded = source.content_utf8.encode("utf-8")
            artifact = artifacts[source.artifact_id]
            if (
                len(encoded) > 65_536
                or len(encoded) != artifact.byte_length
                or hashlib.sha256(encoded).hexdigest() != artifact.sha256
            ):
                raise ValueError("source byte length/hash does not match its artifact")
        for span in spans.values():
            if span.source_id not in sources or span.colour not in colours:
                raise ValueError("span references unknown source or nominal colour")
            source = sources[span.source_id]
            encoded = source.content_utf8.encode("utf-8")
            if span.source_sha256 != artifacts[source.artifact_id].sha256 or span.end_byte > len(
                encoded
            ):
                raise ValueError("span source binding or bounds mismatch")
            segment = encoded[span.start_byte : span.end_byte]
            segment.decode("utf-8")  # Refuse intervals cutting through a code point.
            if hashlib.sha256(segment).hexdigest() != span.span_sha256:
                raise ValueError("source span bytes do not match span hash")
        for operator in operators.values():
            if not set(operator.input_colours + (operator.output_colour,)) <= colours.keys():
                raise ValueError("operator uses an undeclared nominal colour")
            if not set(operator.ideal_ids) <= ideals.keys():
                raise ValueError("operator uses an undeclared congruence ideal")
        for tree in self.trees:
            _check_tree(tree, spans, colours, operators)
        fibers = _unique(self.fibers, "fiber_id")
        _unique(self.bundles, "bundle_id")
        for bundle in self.bundles:
            if any(fiber_id not in fibers for fiber_id in bundle.fiber_ids):
                raise ValueError("bundle references an unknown fiber")
            if any(fibers[fiber_id].dimension != bundle.rank for fiber_id in bundle.fiber_ids):
                raise ValueError("bundle fiber dimension does not match its declared rank")
        densities = _unique(self.densities, "density_id")
        for declaration in self.dpo_declarations:
            _require_owner_source(
                artifacts,
                declaration.owner_source_artifact_id,
                "omega_engine_pfp/domain/bounded_contexts/mathematics/rewriting/finite_dpo.py",
            )
        for receipt in self.receipts:
            if isinstance(receipt, SignedReceiptMetadata):
                _require_owner_source(
                    artifacts,
                    receipt.verifier_source_artifact_id,
                    "omega_engine/crates_rs/omega_epistemic_immune_system/src/authenticated.rs",
                )
        for density in densities.values():
            _require_owner_source(
                artifacts,
                density.owner_source_artifact_id,
                "omega_engine/crates_rs/omega_quantum_physics/src/density_matrix.rs",
            )
            if (
                density.fiber_id not in fibers
                or density.dimension != fibers[density.fiber_id].dimension
            ):
                raise ValueError("density/fiber identity or dimension mismatch")
        for step in self.rg_steps:
            _require_owner_source(
                artifacts,
                step.owner_source_artifact_id,
                "omega_engine/crates_rs/omega_quantum_physics/src/density_matrix.rs",
            )
            if step.fine_density_id not in densities or step.coarse_density_id not in densities:
                raise ValueError("RG step references an unknown density declaration")
            fine = densities[step.fine_density_id]
            coarse = densities[step.coarse_density_id]
            fine_factors = fibers[fine.fiber_id].tensor_factors
            coarse_factors = fibers[coarse.fiber_id].tensor_factors
            index = 0 if step.operation == "partial_trace_first" else 1
            if len(fine_factors) != 2 or fine_factors[index].factor_id != step.trace_factor_id:
                raise ValueError(
                    "existing owner requires an explicit matching two-factor partial trace"
                )
            if coarse_factors != (fine_factors[1 - index],):
                raise ValueError("coarse fiber must retain exactly the untraced factor")
            required = {
                fine.matrix_artifact_id,
                coarse.matrix_artifact_id,
                step.channel_artifact_id,
            }
            if not required <= set(step.channel_laws.subject_artifact_ids):
                raise ValueError(
                    "channel-law declaration must bind fine, coarse and channel artifacts"
                )
        return self

