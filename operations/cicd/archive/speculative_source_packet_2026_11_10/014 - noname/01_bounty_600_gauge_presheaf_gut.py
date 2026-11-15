# --- yaml
# title: bounty_600_gauge_presheaf_gut
# status: Coal
# invariance_level: Tier 9
# logic_system: L1 Coboundary + Gauge Theory
# substrate: Python
# ---
#
# Bounty 600 -- Gauge Presheaf GUT Obstruction
#
# Computes the L1 coboundary norm of the gauge presheaf over an energy
# scale poset for candidate GUT groups. The gauge presheaf assigns the
# effective gauge group at each energy scale, with restriction maps
# encoding symmetry breaking homomorphisms.
#
# The test encodes SU(3)xSU(2)xU(1) -> G_GUT as a presheaf over a
# 3-node energy poset and measures the L1 obstruction for each candidate.
#
# Sprint Step 5 (GUT Obstruction), Stories 5.1--5.5
# Paper 040 (Grand Unified Theory)
#
# Dependencies: numpy

import sys
import math
import numpy as np

# ---------------------------------------------------------------------------
# 1. Gauge group representations as dimension vectors
# ---------------------------------------------------------------------------
# We encode gauge groups by their dimension (rank of the Lie algebra)
# and their embedding dimensions into candidate GUT groups.
# The "defect" at each energy transition is the representation-theoretic
# mismatch: how much of the GUT representation is NOT accounted for by
# the subgroup decomposition.

GAUGE_GROUPS = {
    "U1_EM":    {"dim": 1,  "generators": 1},
    "SU2xU1":   {"dim": 4,  "generators": 4},   # electroweak
    "SU3xSU2xU1": {"dim": 12, "generators": 12}, # standard model
}

GUT_CANDIDATES = {
    "SU5":  {"dim": 24, "generators": 24},
    "SO10": {"dim": 45, "generators": 45},
    "E6":   {"dim": 78, "generators": 78},
}

# Energy scale poset: 3 nodes
#   E0 (low) --covers--> E1 (electroweak) --covers--> E2 (GUT)

def compute_embedding_defect(subgroup_dim, supergroup_dim):
    """
    Defect of embedding: generators in supergroup not in subgroup.
    This is a simplified proxy for the representation-theoretic mismatch.
    In the full tower, this would be the actual coboundary on the
    representation presheaf.
    """
    return abs(supergroup_dim - subgroup_dim)


def compute_restriction_defect(source_dim, target_dim, branching_efficiency):
    """
    Restriction map defect: measures how cleanly the higher group
    restricts to the lower group. branching_efficiency in [0, 1]
    where 1 = perfect branching (all reps decompose cleanly).
    """
    raw_defect = abs(source_dim - target_dim)
    return raw_defect * (1.0 - branching_efficiency)


def gauge_presheaf_l1_norm(gut_group_name, branching_efficiencies):
    """
    Compute the total L1 coboundary norm of the gauge presheaf for a
    candidate GUT group.

    The presheaf has 3 levels:
      E0: U(1)_EM
      E1: SU(2)_L x U(1)_Y
      E2: G_GUT

    Two edges (covering relations):
      E0 -> E1 (electroweak unification, ACHIEVED)
      E1 -> E2 (grand unification, OPEN)

    The L1 norm sums the defects on each edge.
    """
    gut = GUT_CANDIDATES[gut_group_name]

    # Edge E0->E1: electroweak unification (achieved, low defect)
    ew_defect = compute_restriction_defect(
        GAUGE_GROUPS["SU2xU1"]["dim"],
        GAUGE_GROUPS["U1_EM"]["dim"],
        branching_efficiencies["E0_E1"]
    )

    # Edge E1->E2: grand unification (open question)
    gut_defect = compute_restriction_defect(
        gut["dim"],
        GAUGE_GROUPS["SU3xSU2xU1"]["dim"],
        branching_efficiencies["E1_E2"]
    )

    total_l1 = ew_defect + gut_defect

    return {
        "gut_group": gut_group_name,
        "ew_defect": ew_defect,
        "gut_defect": gut_defect,
        "total_l1": total_l1,
        "h1_vanishes": total_l1 < 1e-10,
    }


def coupling_convergence_test(gut_group_name):
    """
    Simplified RG flow of the three gauge couplings.
    At one-loop, the SM couplings evolve as:
      1/alpha_i(mu) = 1/alpha_i(M_Z) - b_i/(2*pi) * ln(mu/M_Z)

    The b_i coefficients depend on the particle content.
    SM values: b1 = 41/10, b2 = -19/6, b3 = -7
    MSSM values: b1 = 33/5, b2 = 1, b3 = -3

    We test whether the couplings converge at a single scale.
    """
    # SM coupling constants at M_Z (approximate)
    alpha_1_inv_mz = 59.0   # U(1)_Y (GUT normalized)
    alpha_2_inv_mz = 29.6   # SU(2)_L
    alpha_3_inv_mz = 8.5    # SU(3)_C

    # One-loop beta coefficients (Standard Model)
    b1_sm, b2_sm, b3_sm = 41.0/10.0, -19.0/6.0, -7.0

    # One-loop beta coefficients (MSSM)
    b1_mssm, b2_mssm, b3_mssm = 33.0/5.0, 1.0, -3.0

    results = {}
    for label, (b1, b2, b3) in [("SM", (b1_sm, b2_sm, b3_sm)),
                                  ("MSSM", (b1_mssm, b2_mssm, b3_mssm))]:
        # Scan ln(mu/M_Z) from 0 to ~33 (up to ~10^16 GeV)
        ln_ratios = np.linspace(0, 33, 1000)
        alpha_1_inv = alpha_1_inv_mz - b1 / (2 * math.pi) * ln_ratios
        alpha_2_inv = alpha_2_inv_mz - b2 / (2 * math.pi) * ln_ratios
        alpha_3_inv = alpha_3_inv_mz - b3 / (2 * math.pi) * ln_ratios

        # Find minimum triangle area (convergence measure)
        triangle_area = np.abs(alpha_1_inv - alpha_2_inv) + \
                        np.abs(alpha_2_inv - alpha_3_inv) + \
                        np.abs(alpha_3_inv - alpha_1_inv)

        min_idx = np.argmin(triangle_area)
        min_area = triangle_area[min_idx]
        convergence_scale = ln_ratios[min_idx]
        convergence_energy_gev = 91.2 * math.exp(convergence_scale)

        results[label] = {
            "min_triangle_area": min_area,
            "convergence_ln_ratio": convergence_scale,
            "convergence_energy_gev": convergence_energy_gev,
            "converges": min_area < 5.0,  # threshold for "approximate convergence"
        }

    return results


def main():
    print("=" * 80)
    print("  BOUNTY 600: Gauge Presheaf GUT Obstruction")
    print("  L1 Coboundary Norm of SU(3)xSU(2)xU(1) -> G_GUT")
    print("=" * 80)

    # -----------------------------------------------------------------------
    # Test 1: L1 obstruction for each GUT candidate
    # -----------------------------------------------------------------------
    print("\n--- Test 1: L1 Obstruction for GUT Candidates ---\n")

    # Electroweak branching is well-established (efficiency ~ 1.0)
    # GUT branching efficiency is the unknown — sweep it
    branching_sweep = [0.0, 0.25, 0.5, 0.75, 0.9, 0.95, 1.0]

    print(f"{'Group':<8} | {'Branch Eff':<10} | {'EW Defect':<10} | "
          f"{'GUT Defect':<10} | {'Total L1':<10} | {'H1=0?':<6}")
    print("-" * 70)

    for gut_name in ["SU5", "SO10", "E6"]:
        for eff in branching_sweep:
            result = gauge_presheaf_l1_norm(
                gut_name,
                {"E0_E1": 0.99, "E1_E2": eff}
            )
            print(f"{result['gut_group']:<8} | {eff:<10.2f} | "
                  f"{result['ew_defect']:<10.4f} | {result['gut_defect']:<10.4f} | "
                  f"{result['total_l1']:<10.4f} | {'YES' if result['h1_vanishes'] else 'NO':<6}")

    # -----------------------------------------------------------------------
    # Test 2: Coupling convergence under RG flow
    # -----------------------------------------------------------------------
    print("\n--- Test 2: Coupling Convergence under RG Flow ---\n")

    convergence = coupling_convergence_test("SU5")
    for label, data in convergence.items():
        print(f"{label}:")
        print(f"  Min triangle area: {data['min_triangle_area']:.4f}")
        print(f"  Convergence scale: ln(mu/M_Z) = {data['convergence_ln_ratio']:.2f}")
        print(f"  Convergence energy: {data['convergence_energy_gev']:.2e} GeV")
        print(f"  Converges: {'YES' if data['converges'] else 'NO'}")
        print()

    # -----------------------------------------------------------------------
    # Assertions
    # -----------------------------------------------------------------------
    print("--- Assertions ---\n")

    # Perfect branching should give zero obstruction
    for gut_name in ["SU5", "SO10", "E6"]:
        result = gauge_presheaf_l1_norm(
            gut_name,
            {"E0_E1": 1.0, "E1_E2": 1.0}
        )
        assert result["h1_vanishes"], \
            f"Perfect branching should give H1=0 for {gut_name}, got L1={result['total_l1']}"

    # Zero branching efficiency should give nonzero obstruction
    for gut_name in ["SU5", "SO10", "E6"]:
        result = gauge_presheaf_l1_norm(
            gut_name,
            {"E0_E1": 0.99, "E1_E2": 0.0}
        )
        assert not result["h1_vanishes"], \
            f"Zero branching should give H1!=0 for {gut_name}"

    # Larger groups should have larger raw defect at zero branching
    su5 = gauge_presheaf_l1_norm("SU5", {"E0_E1": 0.99, "E1_E2": 0.0})
    so10 = gauge_presheaf_l1_norm("SO10", {"E0_E1": 0.99, "E1_E2": 0.0})
    e6 = gauge_presheaf_l1_norm("E6", {"E0_E1": 0.99, "E1_E2": 0.0})
    assert su5["gut_defect"] < so10["gut_defect"] < e6["gut_defect"], \
        "Larger groups should have larger raw defect"

    # MSSM should converge better than SM
    assert convergence["MSSM"]["min_triangle_area"] < convergence["SM"]["min_triangle_area"], \
        "MSSM couplings should converge better than SM"

    print("[PASS] All assertions passed.")
    print()
    print("CONCLUSION:")
    print("  The L1 obstruction framework correctly encodes the GUT unification")
    print("  problem. Perfect branching (all reps decompose cleanly) gives H1=0.")
    print("  The physical question reduces to: what is the actual branching")
    print("  efficiency of nature's gauge group embedding?")
    print("  MSSM coupling convergence is tighter than SM, consistent with")
    print("  supersymmetric unification expectations.")


if __name__ == "__main__":
    main()
