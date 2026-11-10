--- yaml
title: paper1_z2_classification
file_name: paper1_z2_classification.md
file_location: ~/anomalon_kernel/.cognition/.anomalon_problem_sets/ANA000000003-The-Sign-Problem/PAPERS/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 29c76fffa45c5d313efaf574637d7a49f9027ab373c177ef6f03532a16a7582e
version: 1
---
# Paper 1: Z₂ Cohomological Classification of the Fermion Sign Problem

**Status:** PARKED — Results solid, needs formal proof + red team review before publication  
**Problem ID:** ANA000000003  
**Date:** 2026-02-18  

## Thesis

The fermion sign problem on a lattice is classified by H¹(G, Z₂) — the first
cohomology of the worldline graph with Z₂ coefficients. This gives a **binary
classifier**:

- **[σ] = 0 ∈ H¹(G, Z₂)** ↔ bipartite lattice ↔ sign-free (Marshall trick works)
- **[σ] ≠ 0 ∈ H¹(G, Z₂)** ↔ non-bipartite lattice ↔ topological sign problem

## Key Results

### 1. Binary Classification (5 lattice geometries)

| Lattice | Bipartite? | Frustration | Status |
|---------|-----------|-------------|--------|
| Square 4×4 | ✓ | 0 at all p_hop | SIGN-FREE |
| Honeycomb 3×3 | ✓ | 0 at all p_hop | SIGN-FREE |
| Square-Octagon 3×3 | ✓ | 0 at all p_hop | SIGN-FREE |
| Triangular 4×4 | ✗ | ~40% at all p_hop | HARD SIGN |
| Kagome 3×3 | ✗ | 28–46% at all p_hop | HARD SIGN |

Tested: 5 geometries × 20 p_hop values = 100 configurations. Zero exceptions.

### 2. Kagome Finite-Size Scaling

```
L=2:  frac = 0.457
L=3:  frac = 0.455
L=4:  frac = 0.396
L=5:  frac = 0.385
L=6:  frac = 0.376
```

Frustration fraction decreases with system size, approaching an asymptotic
value related to the triangle-to-total-plaquette ratio (~1/4 for Kagome).

### 3. Kagome Anomaly

The frustration **fraction** drops at high p_hop (0.46 → 0.28), but the
absolute **count** rises monotonically (81 → 102). New edges create
predominantly even-length cycles (hexagons), diluting the triangle frustration.

### 4. Seed Stability

10 seeds at p_hop=0.9 on Kagome give frac = 0.282–0.324 (std ~1.3%). Stable.

## What's Needed Before Publishing

1. **Formal proof** that bipartite ↔ trivial Z₂ cohomology for this sign assignment.
   (This is essentially equivalent to graph 2-colorability — likely known, need to cite.)
2. **Red team:** Find a bipartite lattice with frustration, or a non-bipartite one without.
   If either exists, the binary classifier fails.
3. **Larger system sizes** for the Kagome scaling (L=10+).
4. **Compare with known QMC results** on these lattices.
5. **Connection to computational complexity** — does H¹ classify the NP-hardness?

## Code

- `omega_core/src/engines/magic_gap.rs` → Rust frustration engine (Z₂WorldlineGraph)
- `legacy_python_catkit/z2_sheaf_cohomology.py` → Python prototype
- `testing/lattice_geometry_scan.py` → 5-geometry scan
- `testing/kagome_deep_dive.py` → Kagome analysis

## References

- Troyer & Wiese, "Computational Complexity and Fundamental Limitations to
  Fermionic Quantum Monte Carlo Simulations" (2005)
- Hatcher, "Algebraic Topology" (2002), Chapter 3
- Hangleiter, Kliesch, Schwarz, Eisert, "Direct Certification of a Class of
  Quantum Simulations" (2017)
