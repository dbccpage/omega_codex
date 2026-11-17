"""Normal forms infrastructure layer: SQLite storage, YAML contract parsing, and multi-hop composition.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from normal_forms.ai import (
        AsrfEvaluationReceipt,
        CodaMurContextEnvelope,
        LossLedger,
        McpGateReceipt,
        ObnfCollisionReceipt,
        RagMcpPipelineReceipt,
        WdnfEvaluationReceipt,
        WitnessedDifference,
        build_context_loss_ledger,
        coda_mur_projection,
        evaluate_asrf_guard,
        evaluate_obnf_projection_collision,
        evaluate_wdnf_candidate_cut,
        observer_freshness_gate,
        run_rag_mcp_pipeline,
    )
    from normal_forms.catalog import check_catalog
    from normal_forms.catalog import check_document
    from normal_forms.catalog import validate_contract
    from normal_forms.contract_model import Finding
    from normal_forms.contract_model import load_yaml
    from normal_forms.contract_paths import CONTRACTS_DIR
    from normal_forms.contract_paths import NORMAL_FORMS_DIR
    from normal_forms.contract_paths import NAMING_RULE_PATH
    from normal_forms.contract_paths import STANDARD_PATH
    from normal_forms.db_context import NormalFormsDbContext
    from normal_forms.evaluator import NormalFormsEvaluator
    from normal_forms.ir_kernel import (
        ConstructiveWitnessPair,
        KernelEvaluationReceipt,
        NFKernelSpec,
        evaluate_fds_via_kernel,
        evaluate_nf_kernel,
        lower_coda_mur_to_kernel_spec,
        lower_fd_to_kernel_spec,
    )
    from normal_forms.ir_lowering import (
        LoweredDecoratorReceipt,
        SqliteLoweredBundle,
        SynthesizedCounterexampleFixture,
        compile_to_python_decorator,
        compile_to_sqlite_triggers,
        install_and_verify_sqlite_bundle,
        lower_kernel_to_python_guard,
        lower_kernel_to_sqlite_trigger,
        lower_to_python_guard,
        lower_to_sqlite_trigger,
        synthesize_counterexample_fixtures,
    )
    from normal_forms.ir_subsumption import (
        CANONICAL_SUBSUMPTION_EDGES,
        ElidedCheckRecord,
        SubsumptionEdge,
        SubsumptionOptimizationReceipt,
        run_kernel_pipeline_with_dce,
        subsumes_contract,
        subsumes_kernel_spec,
        verify_subsumption_poset_laws,
    )
    from normal_forms.ir_wiring import (
        MerkleLossChainEntry,
        NFWiringNode,
        WiringEvaluationReceipt,
        evaluate_wiring_dag,
        guard_pass,
        join_canonical_terminals,
        leaf_pass,
        par_passes,
        seq_passes,
    )
    from normal_forms.migrate_contract import migrate_v0_to_v1
    from normal_forms.multi_hop_composition import (
        CochainExtremaQuantileStageReceipt,
        CodaMurHopSpec,
        ExtendedMultiHopCompositionReceipt,
        MultiHopCompositionReceipt,
        ObserverPosetStageReceipt,
        SalesCochainCdcSpec,
        WatermarkSpec,
        WatermarkedStepReceipt,
        WatermarkedStreamReceipt,
        build_sealed_loss_ledger,
        decode_composite_group_key,
        encode_composite_group_key,
        evaluate_watermarked_cdc_stream_with_observer_poset,
        run_extended_multi_hop_pipeline,
        run_multi_hop_pipeline,
    )
    from normal_forms.sales_cochain import (
        rebalance_quantile_cochain,
        verify_quantile_cochain_invariants,
    )
    from normal_forms._golden_nfs import NormalFormContract
    from normal_forms._golden_nfs import NormalFormContractMetaSchema
    from normal_forms._golden_nfs import NormalFormFoundationalDefinitions
    from normal_forms._golden_nfs import NormalFormStandard
    from normal_forms._golden_nfs import QuadrilateralCriterion
    from normal_forms._golden_nfs import normal_form_contract_schema
    from normal_forms._golden_nfs import normal_form_definitions
    from normal_forms._golden_nfs import normal_form_standard_schema

__all__ = [
    "NormalFormsDbContext",
    "NormalFormsEvaluator",
    "NormalFormContract",
    "NormalFormContractMetaSchema",
    "NormalFormFoundationalDefinitions",
    "QuadrilateralCriterion",
    "NormalFormStandard",
    "normal_form_contract_schema",
    "normal_form_definitions",
    "normal_form_standard_schema",
    "NORMAL_FORMS_DIR",
    "CONTRACTS_DIR",
    "STANDARD_PATH",
    "NAMING_RULE_PATH",
    "Finding",
    "load_yaml",
    "validate_contract",
    "check_document",
    "check_catalog",
    "migrate_v0_to_v1",
    "CochainExtremaQuantileStageReceipt",
    "CodaMurHopSpec",
    "ExtendedMultiHopCompositionReceipt",
    "MultiHopCompositionReceipt",
    "ObserverPosetStageReceipt",
    "SalesCochainCdcSpec",
    "WatermarkSpec",
    "WatermarkedStepReceipt",
    "WatermarkedStreamReceipt",
    "build_sealed_loss_ledger",
    "decode_composite_group_key",
    "encode_composite_group_key",
    "evaluate_watermarked_cdc_stream_with_observer_poset",
    "rebalance_quantile_cochain",
    "run_extended_multi_hop_pipeline",
    "run_multi_hop_pipeline",
    "verify_quantile_cochain_invariants",
    "AsrfEvaluationReceipt",
    "CodaMurContextEnvelope",
    "LossLedger",
    "McpGateReceipt",
    "ObnfCollisionReceipt",
    "RagMcpPipelineReceipt",
    "WdnfEvaluationReceipt",
    "WitnessedDifference",
    "build_context_loss_ledger",
    "coda_mur_projection",
    "evaluate_asrf_guard",
    "evaluate_obnf_projection_collision",
    "evaluate_wdnf_candidate_cut",
    "observer_freshness_gate",
    "run_rag_mcp_pipeline",
    "ConstructiveWitnessPair",
    "KernelEvaluationReceipt",
    "NFKernelSpec",
    "evaluate_fds_via_kernel",
    "evaluate_nf_kernel",
    "lower_coda_mur_to_kernel_spec",
    "lower_fd_to_kernel_spec",
    "CANONICAL_SUBSUMPTION_EDGES",
    "ElidedCheckRecord",
    "SubsumptionEdge",
    "SubsumptionOptimizationReceipt",
    "run_kernel_pipeline_with_dce",
    "subsumes_contract",
    "subsumes_kernel_spec",
    "verify_subsumption_poset_laws",
    "MerkleLossChainEntry",
    "NFWiringNode",
    "WiringEvaluationReceipt",
    "evaluate_wiring_dag",
    "guard_pass",
    "join_canonical_terminals",
    "leaf_pass",
    "par_passes",
    "seq_passes",
    "LoweredDecoratorReceipt",
    "SqliteLoweredBundle",
    "SynthesizedCounterexampleFixture",
    "compile_to_python_decorator",
    "compile_to_sqlite_triggers",
    "install_and_verify_sqlite_bundle",
    "lower_kernel_to_python_guard",
    "lower_kernel_to_sqlite_trigger",
    "lower_to_python_guard",
    "lower_to_sqlite_trigger",
    "synthesize_counterexample_fixtures",
]

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    "check_catalog": ("normal_forms.catalog", "check_catalog"),
    "check_document": ("normal_forms.catalog", "check_document"),
    "validate_contract": ("normal_forms.catalog", "validate_contract"),
    "Finding": ("normal_forms.contract_model", "Finding"),
    "load_yaml": ("normal_forms.contract_model", "load_yaml"),
    "CONTRACTS_DIR": ("normal_forms.contract_paths", "CONTRACTS_DIR"),
    "NORMAL_FORMS_DIR": ("normal_forms.contract_paths", "NORMAL_FORMS_DIR"),
    "STANDARD_PATH": ("normal_forms.contract_paths", "STANDARD_PATH"),
    "NAMING_RULE_PATH": ("normal_forms.contract_paths", "NAMING_RULE_PATH"),
    "NormalFormsDbContext": ("normal_forms.db_context", "NormalFormsDbContext"),
    "NormalFormsEvaluator": ("normal_forms.evaluator", "NormalFormsEvaluator"),
    "migrate_v0_to_v1": ("normal_forms.migrate_contract", "migrate_v0_to_v1"),
    "CochainExtremaQuantileStageReceipt": (
        "normal_forms.multi_hop_composition",
        "CochainExtremaQuantileStageReceipt",
    ),
    "CodaMurHopSpec": ("normal_forms.multi_hop_composition", "CodaMurHopSpec"),
    "ExtendedMultiHopCompositionReceipt": (
        "normal_forms.multi_hop_composition",
        "ExtendedMultiHopCompositionReceipt",
    ),
    "MultiHopCompositionReceipt": ("normal_forms.multi_hop_composition", "MultiHopCompositionReceipt"),
    "ObserverPosetStageReceipt": ("normal_forms.multi_hop_composition", "ObserverPosetStageReceipt"),
    "SalesCochainCdcSpec": ("normal_forms.multi_hop_composition", "SalesCochainCdcSpec"),
    "WatermarkSpec": ("normal_forms.multi_hop_composition", "WatermarkSpec"),
    "WatermarkedStepReceipt": ("normal_forms.multi_hop_composition", "WatermarkedStepReceipt"),
    "WatermarkedStreamReceipt": ("normal_forms.multi_hop_composition", "WatermarkedStreamReceipt"),
    "build_sealed_loss_ledger": ("normal_forms.multi_hop_composition", "build_sealed_loss_ledger"),
    "decode_composite_group_key": ("normal_forms.multi_hop_composition", "decode_composite_group_key"),
    "encode_composite_group_key": ("normal_forms.multi_hop_composition", "encode_composite_group_key"),
    "evaluate_watermarked_cdc_stream_with_observer_poset": (
        "normal_forms.multi_hop_composition",
        "evaluate_watermarked_cdc_stream_with_observer_poset",
    ),
    "rebalance_quantile_cochain": ("normal_forms.sales_cochain", "rebalance_quantile_cochain"),
    "run_extended_multi_hop_pipeline": (
        "normal_forms.multi_hop_composition",
        "run_extended_multi_hop_pipeline",
    ),
    "run_multi_hop_pipeline": ("normal_forms.multi_hop_composition", "run_multi_hop_pipeline"),
    "verify_quantile_cochain_invariants": (
        "normal_forms.sales_cochain",
        "verify_quantile_cochain_invariants",
    ),
    "AsrfEvaluationReceipt": ("normal_forms.ai", "AsrfEvaluationReceipt"),
    "CodaMurContextEnvelope": ("normal_forms.ai", "CodaMurContextEnvelope"),
    "LossLedger": ("normal_forms.ai", "LossLedger"),
    "McpGateReceipt": ("normal_forms.ai", "McpGateReceipt"),
    "ObnfCollisionReceipt": ("normal_forms.ai", "ObnfCollisionReceipt"),
    "RagMcpPipelineReceipt": ("normal_forms.ai", "RagMcpPipelineReceipt"),
    "WdnfEvaluationReceipt": ("normal_forms.ai", "WdnfEvaluationReceipt"),
    "WitnessedDifference": ("normal_forms.ai", "WitnessedDifference"),
    "build_context_loss_ledger": ("normal_forms.ai", "build_context_loss_ledger"),
    "coda_mur_projection": ("normal_forms.ai", "coda_mur_projection"),
    "evaluate_asrf_guard": ("normal_forms.ai", "evaluate_asrf_guard"),
    "evaluate_obnf_projection_collision": ("normal_forms.ai", "evaluate_obnf_projection_collision"),
    "evaluate_wdnf_candidate_cut": ("normal_forms.ai", "evaluate_wdnf_candidate_cut"),
    "observer_freshness_gate": ("normal_forms.ai", "observer_freshness_gate"),
    "run_rag_mcp_pipeline": ("normal_forms.ai", "run_rag_mcp_pipeline"),
    "ConstructiveWitnessPair": ("normal_forms.ir_kernel", "ConstructiveWitnessPair"),
    "KernelEvaluationReceipt": ("normal_forms.ir_kernel", "KernelEvaluationReceipt"),
    "NFKernelSpec": ("normal_forms.ir_kernel", "NFKernelSpec"),
    "evaluate_fds_via_kernel": ("normal_forms.ir_kernel", "evaluate_fds_via_kernel"),
    "evaluate_nf_kernel": ("normal_forms.ir_kernel", "evaluate_nf_kernel"),
    "lower_coda_mur_to_kernel_spec": ("normal_forms.ir_kernel", "lower_coda_mur_to_kernel_spec"),
    "lower_fd_to_kernel_spec": ("normal_forms.ir_kernel", "lower_fd_to_kernel_spec"),
    "CANONICAL_SUBSUMPTION_EDGES": ("normal_forms.ir_subsumption", "CANONICAL_SUBSUMPTION_EDGES"),
    "ElidedCheckRecord": ("normal_forms.ir_subsumption", "ElidedCheckRecord"),
    "SubsumptionEdge": ("normal_forms.ir_subsumption", "SubsumptionEdge"),
    "SubsumptionOptimizationReceipt": ("normal_forms.ir_subsumption", "SubsumptionOptimizationReceipt"),
    "run_kernel_pipeline_with_dce": ("normal_forms.ir_subsumption", "run_kernel_pipeline_with_dce"),
    "subsumes_contract": ("normal_forms.ir_subsumption", "subsumes_contract"),
    "subsumes_kernel_spec": ("normal_forms.ir_subsumption", "subsumes_kernel_spec"),
    "verify_subsumption_poset_laws": ("normal_forms.ir_subsumption", "verify_subsumption_poset_laws"),
    "MerkleLossChainEntry": ("normal_forms.ir_wiring", "MerkleLossChainEntry"),
    "NFWiringNode": ("normal_forms.ir_wiring", "NFWiringNode"),
    "WiringEvaluationReceipt": ("normal_forms.ir_wiring", "WiringEvaluationReceipt"),
    "evaluate_wiring_dag": ("normal_forms.ir_wiring", "evaluate_wiring_dag"),
    "guard_pass": ("normal_forms.ir_wiring", "guard_pass"),
    "join_canonical_terminals": ("normal_forms.ir_wiring", "join_canonical_terminals"),
    "leaf_pass": ("normal_forms.ir_wiring", "leaf_pass"),
    "par_passes": ("normal_forms.ir_wiring", "par_passes"),
    "seq_passes": ("normal_forms.ir_wiring", "seq_passes"),
    "LoweredDecoratorReceipt": ("normal_forms.ir_lowering", "LoweredDecoratorReceipt"),
    "SqliteLoweredBundle": ("normal_forms.ir_lowering", "SqliteLoweredBundle"),
    "SynthesizedCounterexampleFixture": (
        "normal_forms.ir_lowering",
        "SynthesizedCounterexampleFixture",
    ),
    "compile_to_python_decorator": (
        "normal_forms.ir_lowering",
        "compile_to_python_decorator",
    ),
    "compile_to_sqlite_triggers": (
        "normal_forms.ir_lowering",
        "compile_to_sqlite_triggers",
    ),
    "install_and_verify_sqlite_bundle": (
        "normal_forms.ir_lowering",
        "install_and_verify_sqlite_bundle",
    ),
    "lower_to_python_guard": ("normal_forms.ir_lowering", "lower_to_python_guard"),
    "lower_kernel_to_python_guard": ("normal_forms.ir_lowering", "lower_kernel_to_python_guard"),
    "lower_to_sqlite_trigger": ("normal_forms.ir_lowering", "lower_to_sqlite_trigger"),
    "lower_kernel_to_sqlite_trigger": ("normal_forms.ir_lowering", "lower_kernel_to_sqlite_trigger"),
    "synthesize_counterexample_fixtures": (
        "normal_forms.ir_lowering",
        "synthesize_counterexample_fixtures",
    ),
    "NormalFormContract": ("normal_forms._golden_nfs", "NormalFormContract"),
    "NormalFormContractMetaSchema": ("normal_forms._golden_nfs", "NormalFormContractMetaSchema"),
    "NormalFormFoundationalDefinitions": ("normal_forms._golden_nfs", "NormalFormFoundationalDefinitions"),
    "NormalFormStandard": ("normal_forms._golden_nfs", "NormalFormStandard"),
    "QuadrilateralCriterion": ("normal_forms._golden_nfs", "QuadrilateralCriterion"),
    "normal_form_contract_schema": ("normal_forms._golden_nfs", "normal_form_contract_schema"),
    "normal_form_definitions": ("normal_forms._golden_nfs", "normal_form_definitions"),
    "normal_form_standard_schema": ("normal_forms._golden_nfs", "normal_form_standard_schema"),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
