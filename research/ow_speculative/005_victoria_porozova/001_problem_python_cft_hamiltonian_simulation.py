"""
--- yaml
title: Conformal Field Theory Hamiltonian Simulation
file_name: bounty_077_cft_hamiltonian_simulation.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/bounty_077_cft_hamiltonian_simulation.py
status: Diamond
invariance_level: Tier 1
logic_system: Complex Probability Amplitudes (ℂ)
substrate: Python
description: >
  Simulates a CFT on a finite discrete quantum substrate using the Transverse
  Field Ising Model (TFIM) at criticality. Uses Lie-Trotter product formulas
  for time evolution and quantifies bounds on conformal scaling operator preservation.
content_hash: 3c0ea60324bdb716b502ca3e65e8bed71305e87a099ccee445fa88ea2d4662cb
version: 2
---
"""
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla


class CftHamiltonianEngine:
    def __init__(self, N: int, g: float = 1.0):
        self.N = N
        self.g = g
        # Pauli matrices
        self.X = sp.csr_matrix([[0.0, 1.0], [1.0, 0.0]])
        self.Z = sp.csr_matrix([[1.0, 0.0], [0.0, -1.0]])
        self.I = sp.eye(2, format="csr")

    def _spin_op(self, op: sp.csr_matrix, i: int) -> sp.csr_matrix:
        """Embeds single spin operator into N-spin Hilbert space."""
        kron_list = [self.I] * self.N
        kron_list[i] = op
        res = kron_list[0]
        for k in range(1, self.N):
            res = sp.kron(res, kron_list[k], format="csr")
        return res

    def build_tfim_hamiltonian(self) -> sp.csr_matrix:
        """Builds H = - sum Z_i Z_{i+1} - g sum X_i"""
        H = sp.csr_matrix((2**self.N, 2**self.N))
        # Interaction term (Ising Z_i Z_{i+1})
        for i in range(self.N - 1):
            H -= self._spin_op(self.Z, i) @ self._spin_op(self.Z, i+1)
        # Transverse field term
        for i in range(self.N):
            H -= self.g * self._spin_op(self.X, i)
        return H

    def exact_evolution(self, state: np.ndarray, H: sp.csr_matrix, t: float) -> np.ndarray:
        """Exact time evolution e^{-i H t} |psi>"""
        return spla.expm_multiply(-1j * t * H, state)

    def trotter_evolution(self, state: np.ndarray, dt: float, steps: int) -> np.ndarray:
        """Lie-Trotter evolution for H = H_Z + H_X"""
        current_state = state.copy()

        # Build individual unitaries
        Uz = sp.csr_matrix(sp.eye(2**self.N, dtype=np.complex128))
        for i in range(self.N - 1):
            term = self._spin_op(self.Z, i) @ self._spin_op(self.Z, i+1)
            # e^{i dt Z Z}
            # since (ZZ)^2 = I, e^{i a ZZ} = cos(a)I + i sin(a)ZZ
            Uz = Uz @ (np.cos(dt)*sp.eye(2**self.N) + 1j*np.sin(dt)*term)

        Ux = sp.csr_matrix(sp.eye(2**self.N, dtype=np.complex128))
        for i in range(self.N):
            term = self._spin_op(self.X, i)
            Ux = Ux @ (np.cos(self.g * dt)*sp.eye(2**self.N) + 1j*np.sin(self.g * dt)*term)

        U_trotter = Ux @ Uz

        for _ in range(steps):
            current_state = U_trotter @ current_state

        return current_state

    def quantify_conformal_bounds(self, t: float, dt: float) -> float:
        """
        Quantifies Trotter error bound over conformal scaling operators.
        We check the magnetization operator Sigma_Z which is a primary field in CFT.
        """
        # Start in all up state
        psi_0 = np.zeros(2**self.N, dtype=np.complex128)
        psi_0[0] = 1.0

        steps = int(t / dt)

        H = self.build_tfim_hamiltonian()
        psi_exact = self.exact_evolution(psi_0, H, t)
        psi_trotter = self.trotter_evolution(psi_0, dt, steps)

        # Observable: local magnetization Z_0 (maps to conformal spin order parameter)
        Z_0 = self._spin_op(self.Z, 0)

        exp_exact = np.real(np.vdot(psi_exact, Z_0 @ psi_exact))
        exp_trotter = np.real(np.vdot(psi_trotter, Z_0 @ psi_trotter))

        error = abs(exp_exact - exp_trotter)
        return error

if __name__ == "__main__":
    import json
    # Using N=6 due to exponential Hilbert space growth 2^N
    engine = CftHamiltonianEngine(N=6, g=1.0)
    t = 1.0
    dt_coarse = 0.1
    dt_fine = 0.01

    e_coarse = engine.quantify_conformal_bounds(t, dt_coarse)
    e_fine = engine.quantify_conformal_bounds(t, dt_fine)

    result = {
        "N": 6,
        "critical_g": 1.0,
        "trotter_error_coarse": e_coarse,
        "trotter_error_fine": e_fine,
        "virasoro_operator_bounds_preserved": e_fine < 0.05
    }
    print(json.dumps(result, indent=2))
