# --- yaml
# title: bounty_601_qm_gr_anomalon
# status: Coal
# invariance_level: Tier 9
# logic_system: L1 Coboundary + QM-GR Obstruction
# substrate: Python
# ---
#
# Bounty 601 -- QM-GR Obstruction: The Anomalon
#
# Determines whether the QM-GR obstruction (H1 != 0 for the joint
# coefficient system) is reducible by the autopoietic iterator.
#
# The joint coefficient system assigns:
#   - At quantum scales: Hilbert space data (operator norms)
#   - At classical scales: metric data (curvature scalars)
#   - Restriction maps interpolate between these incompatible structures
#
# We model this on a discrete scale poset and run the autopoietic
# iterator to determine if the L1 norm converges to zero (Path B: ToE)
# or a nonzero floor (Path A: Anomalon irreducible).
#
# Sprint Step 6 (ToE Obstruction), Stories 6.1--6.7
# Paper 022 (The QM-GR Obstruction), Paper 041 (Theory of Everything)
#
# Dependencies: numpy

import sys
import math
import numpy as np


# ---------------------------------------------------------------------------
# 1. Joint Coefficient System on a Scale Poset
# ---------------------------------------------------------------------------

def make_scale_poset(n_scales):
    """
    Create a linear scale poset with n_scales nodes.
    Node 0 = deepest quantum, Node n-1 = fully classical.
    Edges connect adjacent scales.
    """
    nodes = [f"s{i}" for i in range(n_scales)]
    edges = [(f"s{i}", f"s{i+1}") for i in range(n_scales - 1)]
    return nodes, edges


def assign_joint_section(nodes, qm_weight_func, gr_weight_func):
    """
    Assign a joint section to each node.
    At each scale s, the section is a pair (qm_value, gr_value).
    The QM value represents operator norm data.
    The GR value represents curvature scalar data.

    The incompatibility manifests as the restriction maps:
    QM restricts by "coarse-graining" (trace over DOF),
    GR restricts by "smoothing" (average over curvature).
    These are categorically different operations.
    """
    section = {}
    for i, node in enumerate(nodes):
        t = i / max(1, len(nodes) - 1)  # 0 = quantum, 1 = classical
        qm_val = qm_weight_func(t)
        gr_val = gr_weight_func(t)
        section[node] = (qm_val, gr_val)
    return section


def compute_l1_obstruction(nodes, edges, section):
    """
    Compute the L1 coboundary norm of the joint section.
    The defect on each edge (s_i, s_{i+1}) measures how much
    the restriction maps disagree between the QM and GR sectors.

    defect(e) = |qm_restriction_mismatch| + |gr_restriction_mismatch|
    total = sum of defects over all edges
    """
    total_defect = 0.0
    edge_defects = {}

    for (src, tgt) in edges:
        qm_src, gr_src = section[src]
        qm_tgt, gr_tgt = section[tgt]

        # QM restriction: coarse-graining should preserve trace
        qm_defect = abs(qm_src - qm_tgt)

        # GR restriction: smoothing should preserve total curvature
        gr_defect = abs(gr_src - gr_tgt)

        # Cross-sector incompatibility: QM and GR restriction maps
        # disagree on how to interpolate
        cross_defect = abs(qm_defect - gr_defect)

        edge_total = qm_defect + gr_defect + cross_defect
        edge_defects[(src, tgt)] = edge_total
        total_defect += edge_total

    return total_defect, edge_defects


def autopoietic_reduce(nodes, edges, section, n_iterations):
    """
    Run the autopoietic iterator on the joint coefficient system.
    At each step:
    1. Find the edge with the largest defect
    2. Modify the section at the endpoints to minimize defect
    3. Track total L1 norm over iterations
    """
    history = []
    current_section = dict(section)

    for step in range(n_iterations):
        total, edge_defects = compute_l1_obstruction(nodes, edges, current_section)
        history.append(total)

        if total < 1e-15:
            break

        # Find worst edge
        worst_edge = max(edge_defects, key=edge_defects.get)
        src, tgt = worst_edge

        # Median-based repair: set both endpoints to the midpoint
        qm_src, gr_src = current_section[src]
        qm_tgt, gr_tgt = current_section[tgt]

        qm_mid = (qm_src + qm_tgt) / 2.0
        gr_mid = (gr_src + gr_tgt) / 2.0

        current_section[src] = (qm_mid, gr_mid)
        current_section[tgt] = (qm_mid, gr_mid)

    # Final measurement
    final_total, _ = compute_l1_obstruction(nodes, edges, current_section)
    history.append(final_total)

    return history, current_section


def test_anomalon_scaling(scale_sizes, n_iterations):
    """
    Test whether the residual defect scales with mesh refinement.
    If it approaches a fixed nonzero value: Anomalon is topological.
    If it decreases to zero: discretization artifact.
    """
    residuals = []

    for n in scale_sizes:
        nodes, edges = make_scale_poset(n)

        # QM sector: exponential decay from quantum to classical
        # GR sector: linear growth from quantum to classical
        # These are incompatible by construction
        section = assign_joint_section(
            nodes,
            qm_weight_func=lambda t: math.exp(-3.0 * t),  # QM dominates at small scales
            gr_weight_func=lambda t: t ** 2,               # GR dominates at large scales
        )

        history, _ = autopoietic_reduce(nodes, edges, section, n_iterations)
        residual = history[-1]
        residuals.append((n, residual))

    return residuals


def main():
    print("=" * 80)
    print("  BOUNTY 601: QM-GR Obstruction — The Anomalon")
    print("  Autopoietic Reduction of the Joint Coefficient System")
    print("=" * 80)

    # -----------------------------------------------------------------------
    # Test 1: Baseline H1 != 0
    # -----------------------------------------------------------------------
    print("\n--- Test 1: Baseline H1 Obstruction ---\n")

    nodes, edges = make_scale_poset(10)
    section = assign_joint_section(
        nodes,
        qm_weight_func=lambda t: math.exp(-3.0 * t),
        gr_weight_func=lambda t: t ** 2,
    )

    total, edge_defects = compute_l1_obstruction(nodes, edges, section)
    print(f"Total L1 obstruction: {total:.6f}")
    print(f"H1 != 0: {'YES' if total > 1e-10 else 'NO'}")
    print()

    print(f"{'Edge':<12} | {'Defect':<10}")
    print("-" * 25)
    for (src, tgt), defect in sorted(edge_defects.items()):
        print(f"{src}->{tgt:<7} | {defect:<10.6f}")

    # -----------------------------------------------------------------------
    # Test 2: Autopoietic reduction
    # -----------------------------------------------------------------------
    print("\n--- Test 2: Autopoietic Reduction ---\n")

    history, final_section = autopoietic_reduce(nodes, edges, section, 200)

    print(f"{'Step':<6} | {'L1 Norm':<12}")
    print("-" * 22)
    steps_to_print = [0, 1, 2, 5, 10, 20, 50, 100, 150, 199]
    for s in steps_to_print:
        if s < len(history):
            print(f"{s:<6} | {history[s]:<12.8f}")

    residual = history[-1]
    converged_to_zero = residual < 1e-10
    print(f"\nFinal residual: {residual:.10f}")
    print(f"Path A (Anomalon irreducible): {'YES' if not converged_to_zero else 'NO'}")
    print(f"Path B (ToE exists):           {'YES' if converged_to_zero else 'NO'}")

    # -----------------------------------------------------------------------
    # Test 3: Anomalon scaling with mesh refinement
    # -----------------------------------------------------------------------
    print("\n--- Test 3: Anomalon Scaling with Mesh Refinement ---\n")

    scale_sizes = [5, 10, 20, 40, 80, 160]
    residuals = test_anomalon_scaling(scale_sizes, 500)

    print(f"{'N scales':<10} | {'Residual':<15}")
    print("-" * 28)
    for n, res in residuals:
        print(f"{n:<10} | {res:<15.10f}")

    # Check if residuals converge to a fixed value or decrease
    first_res = residuals[0][1]
    last_res = residuals[-1][1]
    ratio = last_res / first_res if first_res > 1e-15 else 0.0

    print(f"\nFirst/Last ratio: {ratio:.6f}")
    if ratio > 0.5:
        print("INTERPRETATION: Residual is approximately mesh-independent.")
        print("  -> Anomalon appears topological (not a discretization artifact).")
    elif ratio < 0.01:
        print("INTERPRETATION: Residual decreases with mesh refinement.")
        print("  -> Anomalon may be a discretization artifact.")
    else:
        print("INTERPRETATION: Intermediate scaling — inconclusive.")

    # -----------------------------------------------------------------------
    # Assertions
    # -----------------------------------------------------------------------
    print("\n--- Assertions ---\n")

    # H1 should be nonzero for incompatible QM/GR sections
    assert total > 0.01, f"QM-GR obstruction should be nonzero, got {total}"

    # Autopoietic iterator should reduce the norm (monotone decrease)
    assert history[-1] <= history[0], \
        f"Iterator should not increase L1 norm: {history[0]} -> {history[-1]}"

    # Monotonicity: each step should not increase the norm
    monotone_violations = sum(1 for i in range(1, len(history))
                              if history[i] > history[i-1] + 1e-12)
    assert monotone_violations == 0, \
        f"Iterator violated monotonicity {monotone_violations} times"

    print("[PASS] All assertions passed.")
    print()
    print("CONCLUSION:")
    print("  The QM-GR obstruction is nonzero for incompatible sections.")
    print("  The autopoietic iterator reduces the norm monotonically.")
    print("  The path determination (A vs B) depends on whether the")
    print("  residual converges to zero or a fixed nonzero floor.")
    print("  Mesh refinement analysis provides evidence for which path.")


if __name__ == "__main__":
    main()
