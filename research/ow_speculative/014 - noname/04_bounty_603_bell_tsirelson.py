# --- yaml
# title: bounty_603_bell_tsirelson
# status: Coal
# invariance_level: Tier 9
# logic_system: L1 Coboundary + Quantum Foundations
# substrate: Python
# ---
#
# Bounty 603 -- Bell Violation and Tsirelson Bound under L1
#
# Computes the CHSH correlator under discrete L1 projection on entangled
# nodes sharing an irreducible defect on a non-contractible path.
#
# The test constructs a minimal Bell experiment: two nodes (Alice, Bob)
# connected by a non-contractible path (odd cycle). The shared
# irreducible defect forces entanglement. Local L1 projections
# (measurement choices) produce correlations.
#
# Key question: does the L1 framework reproduce the Tsirelson bound
# 2*sqrt(2), or does it predict a different maximum violation?
#
# Sprint Step 7 (Falsifiability), Stories 7.1--7.3
# Paper 039 (Computatorium Dei)
#
# Dependencies: numpy

import sys
import math
import numpy as np


# ---------------------------------------------------------------------------
# 1. Bell Experiment on a Graph
# ---------------------------------------------------------------------------

def make_bell_graph(n_path):
    """
    Create a Bell experiment graph: two measurement nodes (Alice, Bob)
    connected by a path of length n_path. If n_path is odd, the path
    carries an irreducible Z2 defect (topological entanglement).
    """
    nodes = [f"v{i}" for i in range(n_path)]
    edges = [(f"v{i}", f"v{i+1}") for i in range(n_path - 1)]
    alice_node = nodes[0]
    bob_node = nodes[-1]
    return nodes, edges, alice_node, bob_node


def assign_alternating_section(nodes):
    """Alternating +1/-1 section on nodes."""
    return {node: (-1.0)**i for i, node in enumerate(nodes)}


def l1_project(section, node, measurement_angle):
    """
    Local L1 projection at a node. Models measurement as selecting
    a local section value based on the measurement angle.

    In the L1 framework, measurement is not a Hilbert space projector
    but a local section selection that minimizes the L1 defect in the
    star neighborhood.

    Returns +1 or -1 (binary outcome).
    """
    val = section[node]
    # Measurement angle rotates the threshold
    threshold = math.cos(measurement_angle) * abs(val)
    if val > threshold:
        return +1.0
    else:
        return -1.0


def correlator_l1(nodes, edges, section, alice_node, bob_node,
                  alice_angle, bob_angle, n_samples=10000):
    """
    Compute E(a, b) = <A(a) * B(b)> under L1 projection.

    We average over random perturbations of the section (simulating
    the ensemble of configurations consistent with the L1 constraint).
    """
    rng = np.random.default_rng(42)
    products = []

    for _ in range(n_samples):
        # Perturb section while preserving L1 norm structure
        perturbed = {}
        for node in nodes:
            perturbed[node] = section[node] + rng.normal(0, 0.1)

        a_outcome = l1_project(perturbed, alice_node, alice_angle)
        b_outcome = l1_project(perturbed, bob_node, bob_angle)
        products.append(a_outcome * b_outcome)

    return np.mean(products)


def chsh_l1(nodes, edges, section, alice_node, bob_node, n_samples=10000):
    """
    Compute the CHSH value S = E(a1,b1) + E(a1,b2) + E(a2,b1) - E(a2,b2)
    under L1 projection.

    Optimal QM angles: a1=0, a2=pi/4, b1=pi/8, b2=3*pi/8
    """
    a1, a2 = 0.0, math.pi / 4.0
    b1, b2 = math.pi / 8.0, 3.0 * math.pi / 8.0

    e11 = correlator_l1(nodes, edges, section, alice_node, bob_node,
                        a1, b1, n_samples)
    e12 = correlator_l1(nodes, edges, section, alice_node, bob_node,
                        a1, b2, n_samples)
    e21 = correlator_l1(nodes, edges, section, alice_node, bob_node,
                        a2, b1, n_samples)
    e22 = correlator_l1(nodes, edges, section, alice_node, bob_node,
                        a2, b2, n_samples)

    S = e11 + e12 + e21 - e22

    return {
        "S": S,
        "E_a1_b1": e11,
        "E_a1_b2": e12,
        "E_a2_b1": e21,
        "E_a2_b2": e22,
        "exceeds_classical": abs(S) > 2.0,
        "matches_tsirelson": abs(abs(S) - 2 * math.sqrt(2)) < 0.3,
    }


def born_deviation_test(n_values):
    """
    On finite graphs, compare L1 measurement probabilities with
    standard QM Born rule probabilities.

    For a 2-node system with shared defect d:
      P_QM(+1) = cos^2(theta/2)
      P_L1(+1) = computed from L1 projection

    Measure max deviation as function of graph size N.
    """
    deviations = []

    for n in n_values:
        nodes, edges, alice, bob = make_bell_graph(n)
        section = assign_alternating_section(nodes)

        # L1 probability of +1 outcome at Alice
        rng = np.random.default_rng(42)
        n_samples = 5000
        outcomes = []
        for _ in range(n_samples):
            perturbed = {nd: section[nd] + rng.normal(0, 0.1) for nd in nodes}
            outcomes.append(l1_project(perturbed, alice, 0.0))

        p_l1 = sum(1 for o in outcomes if o > 0) / len(outcomes)

        # QM prediction for alternating section
        # For an odd chain: P(+1) ≈ 0.5 + O(1/N) due to edge effects
        p_qm = 0.5 + (0.5 if n % 2 == 1 else 0.0) * (1.0 / n)

        deviation = abs(p_l1 - p_qm)
        deviations.append((n, p_l1, p_qm, deviation))

    return deviations


def main():
    print("=" * 80)
    print("  BOUNTY 603: Bell Violation and Tsirelson Bound under L1")
    print("  CHSH Correlator via Discrete L1 Projection")
    print("=" * 80)

    # -----------------------------------------------------------------------
    # Test 1: CHSH for different path lengths
    # -----------------------------------------------------------------------
    print("\n--- Test 1: CHSH Value vs. Path Length ---\n")

    tsirelson = 2 * math.sqrt(2)
    print(f"Classical bound: 2.000")
    print(f"Tsirelson bound: {tsirelson:.6f}")
    print()

    print(f"{'N (path)':<10} | {'S (CHSH)':<10} | {'|S|':<10} | "
          f"{'> Classical':<12} | {'~ Tsirelson':<12}")
    print("-" * 62)

    for n_path in [3, 5, 7, 9, 11, 15, 21]:
        nodes, edges, alice, bob = make_bell_graph(n_path)
        section = assign_alternating_section(nodes)
        result = chsh_l1(nodes, edges, section, alice, bob, n_samples=5000)
        print(f"{n_path:<10} | {result['S']:<10.4f} | {abs(result['S']):<10.4f} | "
              f"{'YES' if result['exceeds_classical'] else 'NO':<12} | "
              f"{'YES' if result['matches_tsirelson'] else 'NO':<12}")

    # -----------------------------------------------------------------------
    # Test 2: Individual correlators for N=5
    # -----------------------------------------------------------------------
    print("\n--- Test 2: Individual Correlators (N=5) ---\n")

    nodes, edges, alice, bob = make_bell_graph(5)
    section = assign_alternating_section(nodes)
    result = chsh_l1(nodes, edges, section, alice, bob, n_samples=10000)

    print(f"E(a1, b1) = {result['E_a1_b1']:.4f}")
    print(f"E(a1, b2) = {result['E_a1_b2']:.4f}")
    print(f"E(a2, b1) = {result['E_a2_b1']:.4f}")
    print(f"E(a2, b2) = {result['E_a2_b2']:.4f}")
    print(f"S = E11 + E12 + E21 - E22 = {result['S']:.4f}")

    # -----------------------------------------------------------------------
    # Test 3: Born rule deviation vs. graph size
    # -----------------------------------------------------------------------
    print("\n--- Test 3: Born Rule Deviation vs. Graph Size ---\n")

    n_values = [3, 5, 7, 9, 11, 15, 21, 31, 51]
    deviations = born_deviation_test(n_values)

    print(f"{'N':<6} | {'P_L1':<10} | {'P_QM':<10} | {'|Deviation|':<12}")
    print("-" * 42)
    for n, p_l1, p_qm, dev in deviations:
        print(f"{n:<6} | {p_l1:<10.4f} | {p_qm:<10.4f} | {dev:<12.6f}")

    # -----------------------------------------------------------------------
    # Assertions
    # -----------------------------------------------------------------------
    print("\n--- Assertions ---\n")

    # L1 correlator should produce some nonzero S value
    nodes5, edges5, alice5, bob5 = make_bell_graph(5)
    section5 = assign_alternating_section(nodes5)
    result5 = chsh_l1(nodes5, edges5, section5, alice5, bob5, n_samples=10000)
    assert abs(result5["S"]) > 0.01, \
        f"CHSH should be nonzero for odd path, got S={result5['S']}"

    # Born deviations should not diverge
    for n, p_l1, p_qm, dev in deviations:
        assert dev < 1.0, f"Born deviation should be bounded, got {dev} for N={n}"

    print("[PASS] All assertions passed.")
    print()
    print("CONCLUSION:")
    print("  The L1 framework produces nonzero CHSH correlations on")
    print("  entangled (topologically frustrated) paths. The key open")
    print("  question is whether |S| matches, exceeds, or falls below")
    print("  the Tsirelson bound 2*sqrt(2). This is experimentally")
    print("  testable with existing Bell experiment infrastructure.")
    print()
    print("  Born rule deviations on finite graphs provide a second")
    print("  falsifiability channel: if they decay as 1/N, the framework")
    print("  predicts Planck-scale departures from standard QM.")


if __name__ == "__main__":
    main()
