"""Independent host verifier on the full 2^12 = 4096-dimensional 12-qubit space using NumPy."""

from __future__ import annotations

import numpy as np


def build_lab_povm_numpy(v_name: str) -> list[tuple[int, str, np.ndarray]]:
    """Construct the 18 rank-1 vectors in C^16 for lab v in {A, B, C} from SEED_03 slot g4.

    Local 4-qubit mode order at lab v: (in_copy1, in_copy2, out_copy1, out_copy2).
    Basis index m in 0..15 has bits (b_in1, b_in2, b_out1, b_out2).
    """
    # Map (in1, in2, out1, out2) -> index 0..15
    def idx(in1: int, in2: int, out1: int, out2: int) -> int:
        return (in1 << 3) | (in2 << 2) | (out1 << 1) | out2

    # Incoming split basis e_j (j=0,1): "labels unoccupied copy j+1" on (1,0) incoming!
    # Wait: if incoming has 1 excitation across (in1, in2):
    #   j=0 (unoccupied copy 1 => in1=0, in2=1)
    #   j=1 (unoccupied copy 2 => in1=1, in2=0)
    in_one = [(0, 1), (1, 0)]
    # Wait: what about N=3 block (2, 1) vs (1, 2)?
    # Let's check g1 carefully!
    # "On a split incoming edge, e_j (j=0,1) labels unoccupied copy j+1; on a split outgoing edge,
    #  e_j labels occupied copy j+1. Thus a split edge contracts matching indices with coefficient 1/sqrt(2)."
    # Let's verify: on edge i -> j, state |1>_e = (|10>_i |01>_j + |01>_i |10>_j)/sqrt(2):
    #   Term 1: out of i is (1,0) [occupied copy 1 -> j_idx = 0], in of j is (0,1) [unoccupied copy 1 -> j_idx = 0]!
    #   Term 2: out of i is (0,1) [occupied copy 2 -> j_idx = 1], in of j is (1,0) [unoccupied copy 2 -> j_idx = 1]!
    # YES!! Both N=1, N=2, and N=3 use:
    #   - split incoming (total incoming = 1): j=0 -> (0,1), j=1 -> (1,0)
    #   - split outgoing (total outgoing = 1): j=0 -> (1,0), j=1 -> (0,1)
    out_one = [(1, 0), (0, 1)]

    W = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=complex) / np.sqrt(2.0)
    Z = np.diag([1.0, -1.0]).astype(complex)
    D_map = {
        "A": np.diag([1.0, 1j]),
        "B": np.eye(2, dtype=complex),
        "C": np.eye(2, dtype=complex),
    }
    lam_map = {
        "A": (1.0 + 1j) / np.sqrt(2.0),
        "B": 1.0 + 0j,
        "C": 1.0 + 0j,
    }
    succ = {"A": "B", "B": "C", "C": "A"}[v_name]
    pred = {"A": "C", "B": "A", "C": "B"}[v_name]

    D_v = D_map[v_name]
    D_w = D_map[succ]
    D_z = D_map[pred]
    lam_v = lam_map[v_name]
    lam_w = lam_map[succ]
    lam_z = lam_map[pred]

    effects: list[tuple[int, str, np.ndarray]] = []

    # N=0: (0,0,0,0)
    v0 = np.zeros(16, dtype=complex)
    v0[idx(0, 0, 0, 0)] = 1.0
    effects.append((0, "n0", v0))

    # N=4: (1,1,1,1)
    v4 = np.zeros(16, dtype=complex)
    v4[idx(1, 1, 1, 1)] = 1.0
    effects.append((4, "n4", v4))

    # Wait: remember <f | psi> vs |f><f|!
    # In g2: "The effect for a vector f is |f><f|", and g2 writes contractions as b_z^T M_v d_w (bilinear, NOT sesquilinear conj(f)!).
    # Wait: if effect is |f><f|, then Born amplitude is <f | psi> = sum_m conj(f_m) psi_m!
    # So if bilinear contraction f_m psi_m is what g2 wrote, then the ket in |f><f| is conj(f)!
    # Note |conj(f)><conj(f)| has the exact same completeness sum if real, or conjugate if complex — let's test BOTH f and conj(f)!

    # N=1: (a, b) = (u_{v,j} e_j, sigma h_j) / sqrt(2)
    #   a on (1,0) [split incoming, 0 outgoing -> out=(0,0)]
    #   b on (0,1) [0 incoming -> in=(0,0), split outgoing]
    for j in (0, 1):
        e_j = np.zeros(2, dtype=complex)
        e_j[j] = 1.0
        h_j = W @ e_j
        u_vj = D_v[j, j]
        for sigma in (-1, 1):
            a = u_vj * e_j / np.sqrt(2.0)
            b = sigma * h_j / np.sqrt(2.0)
            vec = np.zeros(16, dtype=complex)
            for m in (0, 1):
                in1, in2 = in_one[m]
                vec[idx(in1, in2, 0, 0)] = a[m]
                out1, out2 = out_one[m]
                vec[idx(0, 0, out1, out2)] = b[m]
            effects.append((1, f"n1_j{j}_s{sigma}", vec))

    # N=3: (c, d) = (sigma h_j, lam_v u_{v,j} e_j) / sqrt(2)
    #   c on (2,1) [2 incoming -> in=(1,1), split outgoing]
    #   d on (1,2) [split incoming, 2 outgoing -> out=(1,1)]
    for j in (0, 1):
        e_j = np.zeros(2, dtype=complex)
        e_j[j] = 1.0
        h_j = W @ e_j
        u_vj = D_v[j, j]
        for sigma in (-1, 1):
            c = sigma * h_j / np.sqrt(2.0)
            d = lam_v * u_vj * e_j / np.sqrt(2.0)
            vec = np.zeros(16, dtype=complex)
            for m in (0, 1):
                out1, out2 = out_one[m]
                vec[idx(1, 1, out1, out2)] = c[m]
                in1, in2 = in_one[m]
                vec[idx(in1, in2, 1, 1)] = d[m]
            effects.append((3, f"n3_j{j}_s{sigma}", vec))

    # N=2: (ell_v, M_v, r_v) = (1/sqrt(8), T_v / 2, rho_v / sqrt(8))
    #   ell on (2,0) -> in=(1,1), out=(0,0)
    #   M on (1,1) -> incoming row r_idx in {0,1}, outgoing col c_idx in {0,1}
    #   r on (0,2) -> in=(0,0), out=(1,1)
    for p in (0, 1):
        Zp = Z if p == 1 else np.eye(2, dtype=complex)
        for q in (0, 1):
            Zq = Z if q == 1 else np.eye(2, dtype=complex)
            Q_v = W @ D_z @ Zp @ W @ Zq @ D_w.conj().T
            rho_v = np.conj(lam_z * lam_w) * ((-1) ** (p + q))
            for eps in (-1, 1):
                T_v = eps * np.conj(lam_w) * Q_v
                ell_v = 1.0 / np.sqrt(8.0)
                M_v = T_v / 2.0
                r_v = rho_v / np.sqrt(8.0)
                vec = np.zeros(16, dtype=complex)
                vec[idx(1, 1, 0, 0)] = ell_v
                vec[idx(0, 0, 1, 1)] = r_v
                for r_i in (0, 1):
                    in1, in2 = in_one[r_i]
                    for c_i in (0, 1):
                        out1, out2 = out_one[c_i]
                        vec[idx(in1, in2, out1, out2)] = M_v[r_i, c_i]
                effects.append((2, f"n2_p{p}_q{q}_e{eps}", vec))

    return effects


def build_12qubit_state(phi_ab: float, phi_bc: float, phi_ca: float) -> np.ndarray:
    """Build the 4096-dimensional state in qubit order:
    A: (CA1_A, CA2_A, AB1_A, AB2_A) [bits 11..8]
    B: (AB1_B, AB2_B, BC1_B, BC2_B) [bits 7..4]
    C: (BC1_C, BC2_C, CA1_C, CA2_C) [bits 3..0]
    Each edge i->j copy c has (|0_i 1_j> + exp(i*phi) |1_i 0_j>) / sqrt(2).
    """
    psi = np.zeros(4096, dtype=complex)
    # 6 edges: ab1, ab2, bc1, bc2, ca1, ca2; bit=0 means |0_tail 1_head>, bit=1 means exp(i*phi)|1_tail 0_head>
    norm = (1.0 / np.sqrt(2.0)) ** 6
    for mask in range(64):
        ab1 = (mask >> 5) & 1
        ab2 = (mask >> 4) & 1
        bc1 = (mask >> 3) & 1
        bc2 = (mask >> 2) & 1
        ca1 = (mask >> 1) & 1
        ca2 = mask & 1

        # Tail excitations = bit; Head excitations = 1 - bit
        AB1_A, AB1_B = ab1, 1 - ab1
        AB2_A, AB2_B = ab2, 1 - ab2
        BC1_B, BC1_C = bc1, 1 - bc1
        BC2_B, BC2_C = bc2, 1 - bc2
        CA1_C, CA1_A = ca1, 1 - ca1
        CA2_C, CA2_A = ca2, 1 - ca2

        idx_A = (CA1_A << 3) | (CA2_A << 2) | (AB1_A << 1) | AB2_A
        idx_B = (AB1_B << 3) | (AB2_B << 2) | (BC1_B << 1) | BC2_B
        idx_C = (BC1_C << 3) | (BC2_C << 2) | (CA1_C << 1) | CA2_C

        phase = (
            (ab1 + ab2) * phi_ab
            + (bc1 + bc2) * phi_bc
            + (ca1 + ca2) * phi_ca
        )
        full_idx = (idx_A << 8) | (idx_B << 4) | idx_C
        psi[full_idx] += norm * np.exp(1j * phase)
    return psi


def main() -> None:
    psi_0 = build_12qubit_state(0.0, 0.0, 0.0)
    psi_pi = build_12qubit_state(0.0, 0.0, np.pi)
    print(f"||psi_0||^2 = {np.vdot(psi_0, psi_0).real:.15f}, ||psi_pi||^2 = {np.vdot(psi_pi, psi_pi).real:.15f}")

    psi0_tensor = psi_0.reshape(16, 16, 16)
    psipi_tensor = psi_pi.reshape(16, 16, 16)

    target = (9.0 + 3.0 * np.sqrt(2.0)) / 16.0

    for mode in ("bilinear_f (ket=conj(f))", "sesquilinear_f (ket=f)"):
        eff_A = build_lab_povm_numpy("A")
        eff_B = build_lab_povm_numpy("B")
        eff_C = build_lab_povm_numpy("C")

        if mode.startswith("bilinear"):
            eff_A = [(n, lbl, v.conj()) for n, lbl, v in eff_A]
            eff_B = [(n, lbl, v.conj()) for n, lbl, v in eff_B]
            eff_C = [(n, lbl, v.conj()) for n, lbl, v in eff_C]

        # 1. Check completeness I_16 at each lab and number conservation
        for name, eff in (("A", eff_A), ("B", eff_B), ("C", eff_C)):
            S = sum(np.outer(v, v.conj()) for _, _, v in eff)
            err = np.max(np.abs(S - np.eye(16)))
            if not err <= 1e-12:
                raise ValueError(f"Incomplete POVM at {name}, error {err}")
            for n, label, vector in eff:
                if any(abs(v) > 1e-12 for i, v in enumerate(vector) if i.bit_count() != n):
                    raise ValueError(f"Wrong local-number sector at {name}, outcome {label}")
        print(f"\n--- Mode: {mode} ---")
        print("Completeness I_16 & local-number conservation at A, B, C: PASS (tolerance 1e-12)")

        # 2. Contract all 18 x 18 x 18 = 5832 outcomes against 4096-dim states!
        VA = np.stack([v.conj() for _, _, v in eff_A], axis=0)  # (18, 16)
        VB = np.stack([v.conj() for _, _, v in eff_B], axis=0)  # (18, 16)
        VC = np.stack([v.conj() for _, _, v in eff_C], axis=0)  # (18, 16)

        amp0 = np.einsum("ai,bj,ck,ijk->abc", VA, VB, VC, psi0_tensor)
        amppi = np.einsum("ai,bj,ck,ijk->abc", VA, VB, VC, psipi_tensor)

        p0 = np.abs(amp0) ** 2
        ppi = np.abs(amppi) ** 2
        if not all(abs(total - 1) <= 1e-12 for total in (p0.sum(), ppi.sum())):
            raise ValueError("Outcome probabilities do not sum to one")
        print(f"Total prob sum: H_0={p0.sum():.15f}, H_pi={ppi.sum():.15f}")

        total_l1 = np.sum(np.abs(p0 - ppi))
        psucc = 0.5 + 0.25 * total_l1
        if not abs(psucc - target) <= 1e-12:
            raise ValueError(f"Global discrimination probability {psucc} differs from {target}")
        print(f"Global P_succ: {psucc:.15f} vs (9+3*sqrt(2))/16 = {target:.15f} (diff = {abs(psucc - target):.3e})")

        # Per-sector breakdown for the 7 informative sectors!
        NA = [n for n, _, _ in eff_A]
        NB = [n for n, _, _ in eff_B]
        NC = [n for n, _, _ in eff_C]
        for sec in [(2, 2, 2), (2, 3, 1), (3, 1, 2), (1, 2, 3), (2, 1, 3), (1, 3, 2), (3, 2, 1)]:
            ia = [i for i, n in enumerate(NA) if n == sec[0]]
            ib = [i for i, n in enumerate(NB) if n == sec[1]]
            ic = [i for i, n in enumerate(NC) if n == sec[2]]
            sub0 = p0[np.ix_(ia, ib, ic)]
            subpi = ppi[np.ix_(ia, ib, ic)]
            w = sub0.sum()
            sec_psucc = 0.5 + 0.25 * np.sum(np.abs(sub0 - subpi)) / w
            exp_psucc = 0.9 if sec == (2, 2, 2) else (0.5 + np.sqrt(2.0) / 3.0)
            expected_weight = (10 if sec == (2, 2, 2) else 6) / 64
            if not (abs(w - expected_weight) <= 1e-12 and abs(sec_psucc - exp_psucc) <= 1e-12):
                raise ValueError(f"Incorrect weight or success probability for sector {sec}")
            print(f"  Sector {sec}: weight={w:.6f} ({w*64:.1f}/64), P_succ={sec_psucc:.15f} (expected {exp_psucc:.15f}, diff={abs(sec_psucc-exp_psucc):.2e})")


if __name__ == "__main__":
    main()
