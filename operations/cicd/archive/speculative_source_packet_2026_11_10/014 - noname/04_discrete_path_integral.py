import cmath
from collections import defaultdict
import math

# Step 4: Discrete Path Integral
# (Paper Section 5.4 — Signed Propagation Operator and Standing Modes)
#
# Clean single-parameter model: phase = exp(i * alpha * turn)
# where turn=1 if direction changed, 0 otherwise.
# Single tunable parameter: alpha.
#
# This script runs a parameter sweep over T and alpha values,
# comparing quantum distributions against the classical binomial.

def evolve(T, alpha):
    """Evolve a 1D quantum walk with phase shift on turns."""
    state = {(0, None): 1.0 + 0j}

    for _ in range(T):
        new_state = defaultdict(complex)
        for (x, last_dir), amp in state.items():
            # step right (+1)
            new_dir = +1
            turn = 1 if (last_dir is not None and last_dir != new_dir) else 0
            new_state[(x+1, new_dir)] += amp * cmath.exp(1j * alpha * turn)

            # step left (-1)
            new_dir = -1
            turn = 1 if (last_dir is not None and last_dir != new_dir) else 0
            new_state[(x-1, new_dir)] += amp * cmath.exp(1j * alpha * turn)
        state = new_state

    psi = defaultdict(complex)
    for (x, _), amp in state.items():
        psi[x] += amp
    return psi

def compute_probabilities(psi):
    probs = {x: abs(a)**2 for x, a in psi.items()}
    norm = sum(probs.values())
    if norm < 1e-15:
        return {x: 0.0 for x in probs}
    return {x: p / norm for x, p in probs.items()}

def classical_distribution(T):
    from math import comb
    probs = {}
    for k in range(T+1):
        x = 2*k - T
        probs[x] = comb(T, k) / (2**T)
    return probs

def main():
    Ts = [10, 20, 40]
    alphas = [0.0, 0.3, 0.8, math.pi/2, math.pi, 2.0*math.pi]

    for T in Ts:
        c_probs = classical_distribution(T)
        print(f"\n==========================================")
        print(f"            T = {T}")
        print(f"==========================================")

        q_results = {}
        for alpha in alphas:
            psi = evolve(T, alpha)
            q_results[alpha] = compute_probabilities(psi)

        print(f"{'x':>4} | {'Classical':>9}", end="")
        for a in alphas:
            print(f" | a={a:.2f}", end="")
        print("\n" + "-" * (17 + 10*len(alphas)))

        for x in sorted(c_probs.keys()):
            if c_probs.get(x, 0) < 1e-4 and all(q.get(x, 0) < 1e-4 for q in q_results.values()):
                continue

            print(f"{x:4d} | {c_probs.get(x,0):9.4f}", end="")
            for a in alphas:
                print(f" | {q_results[a].get(x,0):6.4f}", end="")
            print()

    # Assertions
    #
    # NOTE: alpha=0 does NOT reproduce the classical binomial because the walk
    # carries direction state (correlated walk). The binomial assumes independent
    # coin flips. Alpha=0 produces a PEAKED distribution, not binomial.
    # Alpha=2*pi should match alpha=0 exactly (full U(1) rotation).

    psi_zero = evolve(20, 0.0)
    q_zero = compute_probabilities(psi_zero)

    # alpha=0 must produce real-valued amplitudes (no imaginary component)
    psi_zero_raw = evolve(20, 0.0)
    assert all(abs(a.imag) < 1e-12 for a in psi_zero_raw.values()), \
        "alpha=0 amplitudes must be real"

    # alpha=2*pi should match alpha=0 exactly (full rotation = identity)
    psi_2pi = evolve(20, 2.0 * math.pi)
    q_2pi = compute_probabilities(psi_2pi)
    max_2pi_diff = max(abs(q_2pi.get(x, 0) - q_zero.get(x, 0))
                       for x in set(q_2pi) | set(q_zero))
    assert max_2pi_diff < 1e-8, f"alpha=2*pi must match alpha=0, max_diff={max_2pi_diff}"

    # alpha=pi/2 distribution must differ from alpha=0 (quantum interference)
    psi_half = evolve(20, math.pi/2)
    q_half = compute_probabilities(psi_half)
    max_diff = max(abs(q_half.get(x, 0) - q_zero.get(x, 0))
                   for x in set(q_half) | set(q_zero))
    assert max_diff > 0.01, f"alpha=pi/2 must differ from alpha=0, max_diff={max_diff}"

    print("\nAll assertions passed.")

if __name__ == '__main__':
    main()
