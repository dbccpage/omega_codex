from __future__ import annotations

import ast
import hashlib
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import Any
from omega_engine.moscow.operads.domain.prompt_hierarchy.evaluator import collect_derivation_map_operads
from omega_engine.moscow.operads.domain.prompt_hierarchy.models import (
    DerivationMapOperadReport,
    PromptTreeNode,
)
from omega_engine.moscow.operads.domain.prompt_hierarchy.parser import load_prompt_node_from_binding_dict
from .genesis_relational_derivation_support import (
    COUPLED_BIPARTITE_BINDING_FILENAMES,
    MatrixQ,
    MatrixZ,
    RELATIONAL_BINDING_FILENAMES,
    TRIPARTITE_BINDING_FILENAMES,
    _count_obstructed_spanning_trees,
    _extract_lean_theorem_rhs_tuple,
    _extract_rust_bracket_tuple,
    _extract_rust_int,
    _ident_q,
    _is_spanning_tree,
    _kron_q,
    _kron_z,
    _matadd_q,
    _matmul_q,
    _matmul_z,
    _matvec_z,
    _projector_family_defect_q,
    _trace_q,
    derive_stage_01_survivor_tower_and_retraction,
    derive_stage_02_collision_tagging_and_swap_quotient,
    derive_stage_03_directed_cut_coboundary_vs_chord_obstruction,
    derive_stage_04_three_element_swap_commutator_cyclotomic_receipt,
    derive_stage_05_bipartite_d2_x_d3_prism_factorization,
    derive_stage_06_bipartite_d3_x_d3_exterior_singlet,
    derive_stage_07_tripartite_d3_cubed_schur_weyl_and_levi_civita,
    load_coupled_native_rust_and_lean4_witnesses,
    load_predeclared_relational_operad_locks,
    run_coupled_bipartite_relational_derivation_workflow,
    run_genesis_relational_derivation_workflow,
    run_tripartite_relational_derivation_workflow,
)


@dataclass(frozen=True)
class CoupledNativeWitnessBindingReceipt:
    """Receipt for Rust source and test text and a manifest-pinned omega_codex Lean home reference; no local Lean copy is read or elaborated here."""

    rust_module_relpath: str
    rust_test_relpath: str
    rust_runtime_action: str
    rust_receipt_schema: str
    rust_source_sha256: str
    rust_test_sha256: str
    lean4_module_relpath: str
    lean4_source_sha256: str
    lean4_theorem_names: tuple[str, ...]
    stage1_code_witness: tuple[Any, ...]
    stage1_proof_witness: tuple[Any, ...]
    stage2_code_witness: tuple[Any, ...]
    stage2_proof_witness: tuple[Any, ...]
    stage3_code_witness: tuple[Any, ...]
    stage3_proof_witness: tuple[Any, ...]
    stage4_code_body: tuple[Any, ...]
    stage4_proof_body: tuple[Any, ...]
    stage5_code_witness: tuple[Any, ...]
    stage5_proof_witness: tuple[Any, ...]
    stage6_code_body: tuple[Any, ...]
    stage6_proof_body: tuple[Any, ...]
    stage7_code_body: tuple[Any, ...]
    stage7_proof_body: tuple[Any, ...]
    lean4_home_repo: str
    lean4_home_path: str
    lean4_home_commit: str
    lean4_copy_byte_identical_to_home: bool
    lean4_elaborated_here: bool
    authority_effect: str = "None"
    genesis_effect: str = "None"
