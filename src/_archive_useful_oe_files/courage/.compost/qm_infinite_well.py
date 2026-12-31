import matplotlib.pyplot as plt
import numpy as np

L = 1.0
num_points = 500
x = np.linspace(0, L, num_points)

def calculate_wavefunction(n, x, L):
    return np.sqrt(2/L) * np.sin(n * np.pi * x / L)

n_values = [1, 2, 3]
wavefunctions = {n: calculate_wavefunction(n, x, L) for n in n_values}

fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(10, 12))

for n, psi in wavefunctions.items():
    ax1.plot(x, psi, label=f'n = {n}')
ax1.set_title('Wavefunctions of a Particle in a 1D Infinite Potential Well (L=1)', fontsize=16)
ax1.set_xlabel('Position, x', fontsize=12)
ax1.set_ylabel('Wavefunction, $\\psi_n(x)$', fontsize=12)
ax1.legend(fontsize=10)
ax1.grid(True, linestyle='--', alpha=0.6)

for n, psi in wavefunctions.items():
    probability_density = np.abs(psi)**2
    ax2.plot(x, probability_density, label=f'$|\\psi_{n}(x)|^2$ (n = {n})')
ax2.set_title('Probability Densities of a Particle in a 1D Infinite Potential Well (L=1)', fontsize=16)
ax2.set_xlabel('Position, x', fontsize=12)
ax2.set_ylabel('Probability Density, $|\\psi_n(x)|^2$', fontsize=12)
ax2.legend(fontsize=10)
ax2.grid(True, linestyle='--', alpha=0.6)

plt.show()

print("\n--- Wavefunction Calculations Complete ---")
print(f"Calculated wavefunctions for L = {L} for n = {n_values}.")
print("The plots above visualize these wavefunctions and their corresponding probability densities.")
print("Observe the increasing number of nodes (where psi(x) = 0) for higher energy states (larger n).")
print("The probability density shows where the particle is most likely to be found.")
