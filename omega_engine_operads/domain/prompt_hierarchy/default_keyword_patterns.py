"""Default Keyword Patterns for Built-in Anti-Ops.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence

# Default built-in detectors for standard PFP and claim hygiene anti-ops
DEFAULT_KEYWORD_PATTERNS: dict[str, Sequence[str]] = {
    "pfp.refuse_unlicensed_multiplication": ("multiplication", "multiply", "tensor_product"),
    "pfp.refuse_unlicensed_causality": ("causality", "causal_order", "arrow_of_time"),
    "pfp.refuse_unmapped_continuum_import": (
        "continuous physics",
        "lie algebra",
        "smooth manifold",
        "differential form",
    ),
    "pfp.refuse_scalar_proxy_theorem_substitution": (
        "three_ray_positivity_proxy",
        "parameter_count_equality_proxy",
        "single_nc_point_sample",
        "one_skeleton_euler_proxy",
    ),
    "pfp.refuse_target_fitting_constant_compensation": (
        "unpinned_additive_residual",
        "composite_sum_interval_only",
        "compensating_two_loop_offset",
    ),
    "pfp.refuse_witness_certificate_desynchronization": (
        "unverified_prose_witness_literal",
        "prose_certificate_witness_mismatch",
        "missing_inverse_tree_dressing",
    ),
    "glossa.refuse_missing_claim_envelope": (
        # Checked via structural absence if enforced
    ),
}

__all__ = ["DEFAULT_KEYWORD_PATTERNS"]
