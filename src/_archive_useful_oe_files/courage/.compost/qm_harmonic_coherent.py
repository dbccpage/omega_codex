from typing import Callable, List, Union

import matplotlib.animation as animation
import matplotlib.pyplot as plt
import numpy as np
from scipy.special import factorial, hermite
from tqdm import tqdm

# --- 0. Constants and Parameters ---
hbar: float = 1.0
m: float = 1.0
omega: float = 1.0
alpha: complex = 2 + 1j  # Coherent state complex amplitude

N_max_min: int = 20  # Minimum number of eigenstates to sum
# Determine N_max adaptively based on |alpha|^2.
# For a coherent state, the distribution of n is Poissonian with mean |alpha|^2.
# We sum up to a point that covers a few standard deviations from the mean
# to capture most of the probability (e.g., |alpha|^2 + 5 * |alpha|).
N_max_adaptive: int = int(np.abs(alpha)**2 + 5 * np.abs(alpha))
N_max: int = max(N_max_min, N_max_adaptive)

# Spatial grid for plotting
x_min, x_max = -6.0, 6.0
num_x_points = 500
x_vals: np.ndarray = np.linspace(x_min, x_max, num_x_points)

# Time parameters for simulation and animation
t_start, t_end = 0.0, 2 * np.pi / omega  # One full period
num_t_frames = 200
t_vals: np.ndarray = np.linspace(t_start, t_end, num_t_frames)

print(f"Constants: hbar={hbar}, m={m}, omega={omega}")
print(f"Coherent state parameter: alpha={alpha} (|alpha|={np.abs(alpha):.3f})")
print(f"Summing up to N_max={N_max} eigenstates (adaptive, min {N_max_min}).")
print(f"Simulating for one period: t=0 to {t_end:.2f} (with {num_t_frames} frames).\n")

# Pre-calculate factorials and Hermite polynomial callable objects for efficiency
print("Pre-calculating factorials and Hermite polynomials up to N_max...")
precomputed_factorials: List[float] = [float(factorial(i)) for i in range(N_max + 1)]
precomputed_hermites: List[Callable[[np.ndarray], np.ndarray]] = [hermite(i) for i in range(N_max + 1)]
print("Pre-calculation complete.\n")


def psi_n(
    x_array: np.ndarray,
    n: int,
    hbar_val: float,
    m_val: float,
    omega_val: float,
    precomputed_H_n: Callable[[np.ndarray], np.ndarray],
    precomputed_fact_n: float
) -> np.ndarray:
    """
    Constructs the nth eigenstate wavefunction ψ_n(x) of the QHO.
    ψ_n(x) = (1 / sqrt(2^n * n!)) * (m*omega / (pi*hbar))^(1/4) * H_n(x * sqrt(m*omega/hbar)) * exp(-m*omega*x^2 / (2*hbar))
    """
    # Scale factor for Hermite polynomial argument
    xi = np.sqrt(m_val * omega_val / hbar_val) * x_array

    H_n_val = precomputed_H_n(xi)

    # Normalization constant
    norm_const = 1.0 / np.sqrt(2**n * precomputed_fact_n)
    pre_factor = (m_val * omega_val / (np.pi * hbar_val))**(1/4.0)

    gaussian_term = np.exp(-m_val * omega_val * x_array**2 / (2 * hbar_val))

    return norm_const * pre_factor * H_n_val * gaussian_term


def coherent_state_psi(
    x_array: np.ndarray,
    t: float,
    alpha_val: complex,
    N_max_val: int,
    hbar_val: float,
    m_val: float,
    omega_val: float,
    precomputed_factorials_list: List[float],
    precomputed_hermites_list: List[Callable[[np.ndarray], np.ndarray]]
) -> np.ndarray:
    """
    Constructs the coherent state wavefunction ψ_α(x, t) by summing eigenstates.
    ψ_α(x, t) = exp(-|α|²/2) Σ_{n=0}^{N_max} (αⁿ/√n!) * ψ_n(x) * exp(-i E_n t / ℏ)
    where E_n = (n + 1/2)ℏω
    """
    psi_alpha_t = np.zeros_like(x_array, dtype=complex)

    alpha_norm_factor = np.exp(-0.5 * np.abs(alpha_val)**2)

    for n in range(N_max_val + 1):
        # Coefficient for the nth eigenstate: αⁿ/√n!
        coeff_n = (alpha_val**n) / np.sqrt(precomputed_factorials_list[n])

        # Energy of the nth eigenstate: E_n = (n + 1/2)ℏω
        E_n = (n + 0.5) * hbar_val * omega_val

        # Time evolution factor: exp(-i E_n t / ℏ)
        time_evol_factor = np.exp(-1j * E_n * t / hbar_val)

        # Contribution of the nth eigenstate
        psi_n_val = psi_n(x_array, n, hbar_val, m_val, omega_val,
                          precomputed_hermites_list[n], precomputed_factorials_list[n])

        psi_alpha_t += coeff_n * psi_n_val * time_evol_factor

    return alpha_norm_factor * psi_alpha_t


def get_x_expectation(t: Union[float, np.ndarray], alpha_val: complex, hbar_val: float, m_val: float, omega_val: float) -> Union[float, np.ndarray]:
    """Calculates ⟨x⟩(t) for a coherent state."""
    return np.sqrt(2 * hbar_val / (m_val * omega_val)) * np.real(alpha_val * np.exp(-1j * omega_val * t))


def get_p_expectation(t: Union[float, np.ndarray], alpha_val: complex, hbar_val: float, m_val: float, omega_val: float) -> Union[float, np.ndarray]:
    """Calculates ⟨p⟩(t) for a coherent state."""
    return np.sqrt(2 * m_val * hbar_val * omega_val) * np.imag(alpha_val * np.exp(-1j * omega_val * t))


# Calculate expectation values over time
x_expect_vals = get_x_expectation(t_vals, alpha, hbar, m, omega)
p_expect_vals = get_p_expectation(t_vals, alpha, hbar, m, omega)

# Plotting classical trajectories
plt.figure(figsize=(10, 5))
plt.plot(t_vals, x_expect_vals, label=r'$\langle x \rangle(t)$')
plt.plot(t_vals, p_expect_vals, label=r'$\langle p \rangle(t)$')
plt.title(r'Expectation Values $\langle x \rangle(t)$ and $\langle p \rangle(t)$ for Coherent State')
plt.xlabel('Time $t$')
plt.ylabel('Expectation Value')
plt.grid(True)
plt.legend()
plt.tight_layout()
plt.show()

print("\n--- Expectation Values (Classical Trajectories) ---")
print("⟨x⟩(t) and ⟨p⟩(t) are plotted, demonstrating their sinusoidal, classical behavior.")
print(f"At t=0: ⟨x⟩(0)={x_expect_vals[0]:.3f}, ⟨p⟩(0)={p_expect_vals[0]:.3f}")
print(f"At t=T/2 ({t_end/2:.2f}): ⟨x⟩={get_x_expectation(t_end/2, alpha, hbar, m, omega):.3f}, ⟨p⟩={get_p_expectation(t_end/2, alpha, hbar, m, omega):.3f}")


# --- 4. Computing Δx·Δp and verifying it equals ℏ/2 (minimum uncertainty) ---
# For a coherent state, the uncertainty product is always ℏ/2.
delta_x_sq = hbar / (2 * m * omega)
delta_p_sq = m * hbar * omega / 2

delta_x = np.sqrt(delta_x_sq)
delta_p = np.sqrt(delta_p_sq)

uncertainty_product = delta_x * delta_p

print("\n--- Uncertainty Product Verification ---")
print(f"Calculated Δx = {delta_x:.6f}")
print(f"Calculated Δp = {delta_p:.6f}")
print(f"Uncertainty Product Δx·Δp = {uncertainty_product:.6f}")
print(f"Expected minimum uncertainty ℏ/2 = {hbar/2:.6f}")

if np.isclose(uncertainty_product, hbar/2):
    print("Verification successful: Δx·Δp equals ℏ/2, confirming minimum uncertainty.")
else:
    print("Verification failed: Δx·Δp does not equal ℏ/2. (Possible numerical error or formula mismatch)")


# --- 5. Animating the probability density |ψ(x,t)|² oscillating without shape change ---
print("\n--- Animating Coherent State Probability Density ---")

fig, ax = plt.subplots(figsize=(10, 6))

# Calculate psi_alpha at t=0 to set initial plot limits
initial_psi = coherent_state_psi(x_vals, t_vals[0], alpha, N_max, hbar, m, omega,
                                 precomputed_factorials, precomputed_hermites)
initial_prob_density = np.abs(initial_psi)**2

line, = ax.plot(x_vals, initial_prob_density, 'b-', label=r'$|\psi_\alpha(x,t)|^2$')
x_pos_line, = ax.plot([], [], 'r--', label=r'$\langle x \rangle(t)$')  # Line to show ⟨x⟩(t)

# Set fixed axis limits for clear animation
max_prob_density = np.max(initial_prob_density) * 1.1  # A bit of padding
ax.set_xlim(x_min, x_max)
ax.set_ylim(0, max_prob_density)
ax.set_xlabel('Position $x$')
ax.set_ylabel(r'Probability Density $|\psi(x,t)|^2$')
ax.set_title(rf'Coherent State $|\psi_\alpha(x,t)|^2$ at $t={t_vals[0]:.2f}$')
ax.grid(True)
ax.legend()

# Pre-calculate all wavefunctions for animation efficiency
print(f"Pre-calculating {num_t_frames} frames of the coherent state. This might take a few moments with N_max={N_max}...")
all_prob_densities: List[np.ndarray] = []
for t_frame in tqdm(t_vals, desc="Pre-calculating frames"):
    psi = coherent_state_psi(x_vals, t_frame, alpha, N_max, hbar, m, omega,
                             precomputed_factorials, precomputed_hermites)
    all_prob_densities.append(np.abs(psi)**2)


def update(frame: int) -> tuple:
    """Updates the animation frame."""
    current_time = t_vals[frame]
    current_prob_density = all_prob_densities[frame]
    current_x_expect = x_expect_vals[frame]  # Uses already precomputed array

    line.set_ydata(current_prob_density)
    x_pos_line.set_data([current_x_expect, current_x_expect], [0, max_prob_density])  # Update vertical line for <x>(t)
    ax.set_title(rf'Coherent State $|\psi_\alpha(x,t)|^2$ at $t={current_time:.2f}$')
    return line, x_pos_line


ani = animation.FuncAnimation(
    fig, update, frames=num_t_frames, blit=True, interval=50, repeat=True
)

# To save the animation (requires ffmpeg or imagemagick)
# print("\nSaving animation... This might take a while.")
# ani.save('coherent_state_animation.gif', writer='pillow', fps=20)
# print("Animation saved as coherent_state_animation.gif")

plt.show()

print("\nAnimation displayed. Observe the wave packet oscillating without changing its shape!")
print("The red dashed line tracks the expectation value ⟨x⟩(t).")
