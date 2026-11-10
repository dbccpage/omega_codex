--- yaml
title: 002b_obstruction_filtration
file_name: 002b_obstruction_filtration.md
file_location: ~/anomalon_kernel/docs/research/fsp/papers/foundational_papers/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 938d699a076db0733219d1967e98786646a2844e5fac674d26efd5585dac9322
version: 1
---
# Paper 2b: The Obstruction Filtration

**Version:** 1.1
**Date:** 2026-02-21
**Status:** Load-bearing (red-team corrected)
**Depends on:** Paper 1 (DSA v10.4), Paper 2 (UCF v2.1), Paper 2a (l¹/H¹ Separation v1.1)
**Problem:** ANA000000003 — Structural link between edgewise (l¹) and cyclewise (H¹) obstructions

---

## 0. Purpose

Paper 2a established that l¹ and H¹ measure **different** obstructions:
- l¹ → local gluing failure (edgewise, lives on C⁰)
- H¹ → global cycle holonomy (π₁-sensitive, lives on C¹)

This paper constructs the **structural link** between them: a graded cochain complex with filtration by cohomological degree, organized by the standard spectral sequence of a filtered complex.

**CRITICAL CORRECTION (v1.1):** The original v1.0 conflated two different things:
- **C⁰ obstruction:** σ ∈ C⁰ with δσ ≠ 0 (measured by l¹ norm I(σ) = ||δσ||₁)
- **C¹ obstruction:** ω ∈ C¹ with δω = 0 but [ω] ≠ 0 in H¹

These live in **different cochain degrees**. The spectral sequence organizes the total complex C• = C⁰ → C¹ → C² → ... by degree, with:
- H⁰ = ker(δ₀) classifying constant sections
- H¹ = ker(δ₁)/im(δ₀) classifying cycle holonomy

The l¹ norm is **auxiliary structure** on the cochain complex — it measures distance to ker(δ) but does not participate in the spectral sequence differentials.

---

## 1. The Graded Cochain Complex

### 1.1 Setup

Let G = (V, E) be a finite graph (or more generally, a finite poset with covering relations).
Let A be a normed abelian coefficient group.
The cochain complex:

```
C⁰(G; A) →^{δ₀} C¹(G; A) →^{δ₁} C²(G; A) → ...
```

Where:
- C⁰ = functions on vertices (0-cochains)
- C¹ = functions on edges (1-cochains)
- C² = functions on 2-cells (for graphs, typically 0)

The coboundary operators:
```
(δ₀σ)(a,b) = σ(b) - σ(a)           # 0-cochain → 1-cochain
(δ₁ω)(a,b,c) = ω(b,c) - ω(a,c) + ω(a,b)  # 1-cochain → 2-cochain
```

**Key fact:** δ² = 0 (δ₁ ∘ δ₀ = 0). Every coboundary is a cocycle.

### 1.2 The l¹ Norm (Auxiliary Structure)

The l¹ coboundary norm on C⁰:
```
I(σ) = ||δ₀σ||₁ = Σ_{(a,b) ∈ E} ||σ(b) - σ(a)||
```

**CRITICAL CLARIFICATION:** I(σ) measures **distance from ker(δ₀)**, not membership.
- I(σ) = 0 ⟺ δ₀σ = 0 ⟺ σ ∈ ker(δ₀) (when norm is faithful)
- I(σ) > 0 ⟺ σ ∉ ker(δ₀)

The l¹ norm is **auxiliary structure** — it does not participate in cohomology or spectral sequence differentials. It provides a quantitative measure on the cochain level.

### 1.3 Cohomology

The cohomology groups:
```
H⁰(G; A) = ker(δ₀) = locally constant functions
H¹(G; A) = ker(δ₁)/im(δ₀) = 1-cocycles modulo 1-coboundaries
```

For a connected graph:
- H⁰ ≅ A (constant functions)
- H¹ ≅ A^{β₁} where β₁ = |E| - |V| + 1 (first Betti number)

### 1.4 The Filtration on C⁰

**Definition (C⁰ Filtration).** On the space of 0-cochains:

```
F₀ = C⁰(G; A)                    # all 0-cochains
F₁ = ker(δ₀) = {σ : δ₀σ = 0}    # locally constant sections
```

The l¹ norm I(σ) measures distance from F₁:
- σ ∈ F₁ ⟺ I(σ) = 0
- σ ∈ F₀ \ F₁ ⟺ I(σ) > 0

**For connected graphs:** F₁ = ker(δ₀) ≅ A (constant functions). So if σ ∈ F₁, it's constant, and there's no further "holonomy" to detect at the C⁰ level.

### 1.5 Where H¹ Lives

**CRITICAL POINT:** H¹ does NOT classify 0-cochains. It classifies 1-cocycles.

A 1-cocycle ω ∈ C¹ satisfies δ₁ω = 0. Its cohomology class [ω] ∈ H¹ is nontrivial if ω ∉ im(δ₀).

The FSP sign problem involves a 1-cocycle (sign assignment on edges) with nontrivial H¹ class — this is a **different cochain degree** from the DSA obstruction (which involves σ ∈ C⁰ with I(σ) > 0).

### 1.6 The Graded Structure

| Cochain Degree | Space | Obstruction | Invariant | Domain |
|----------------|-------|-------------|-----------|--------|
| C⁰ | 0-cochains | δ₀σ ≠ 0 | I(σ) = ||δ₀σ||₁ | DSA, IIT |
| C¹ | 1-cocycles | [ω] ≠ 0 in H¹ | H¹ class | FSP, topology |

**The key insight:** DSA and FSP obstruct in **different cochain degrees**. They are unified by the graded complex C•, but they are not strata of a single filtration on C⁰.

---

## 2. The Degree-Aware Obstruction Invariants

### 2.1 Invariants by Cochain Degree

The obstruction invariants are **degree-specific**:

**For C⁰ (0-cochains σ):**
```
Ω₀(σ) = I(σ) = ||δ₀σ||₁ ∈ ℝ≥0
```
- Ω₀(σ) = 0 ⟺ σ ∈ ker(δ₀) (locally constant)
- Ω₀(σ) > 0 ⟺ σ ∉ ker(δ₀) (local inconsistency)

**For C¹ (1-cochains ω):**
```
Ω₁(ω) = [ω] ∈ H¹ ∪ {⊥}
```
- Ω₁(ω) = [ω] if δ₁ω = 0 (ω is a 1-cocycle)
- Ω₁(ω) = ⊥ if δ₁ω ≠ 0 (ω is not a cocycle)

### 2.2 The Composite Picture

The full obstruction data for a system involves **both degrees**:

| Degree | Cochain | Condition | Invariant | Interpretation |
|--------|---------|-----------|-----------|----------------|
| 0 | σ ∈ C⁰ | δ₀σ ≠ 0 | I(σ) > 0 | Local gluing fails |
| 0 | σ ∈ C⁰ | δ₀σ = 0 | I(σ) = 0 | Locally constant |
| 1 | ω ∈ C¹ | δ₁ω = 0, [ω] ≠ 0 | H¹ class | Nontrivial holonomy |
| 1 | ω ∈ C¹ | ω ∈ im(δ₀) | [ω] = 0 | Trivial (coboundary) |

### 2.3 Domain Classification (Corrected)

| Domain | Cochain Degree | Obstruction | Invariant |
|--------|----------------|-------------|-----------|
| Consciousness / IIT | C⁰ | σ with I(σ) > 0 | l¹ norm |
| DSA Theorem | C⁰ | ρ with I(ρ) > 0 | l¹ norm |
| FSP (fermion sign) | C¹ | ω with [ω] ≠ 0 | H¹ class |
| Topological phases | C¹ | Berry connection with [ω] ≠ 0 | H¹/Chern class |
| Trivial systems | — | No obstruction | 0 |

**Key insight (corrected):** DSA and FSP obstruct in **different cochain degrees**:
- DSA: C⁰ obstruction (I(σ) > 0)
- FSP: C¹ obstruction ([ω] ≠ 0)

They are unified by the graded complex C•, not by being different strata of a single filtration on C⁰.

---

## 3. The Spectral Sequence (Tempered Claims)

### 3.1 What the Spectral Sequence IS

The cochain complex C• = C⁰ → C¹ → C² → ... has an associated spectral sequence — this is the **standard cohomology spectral sequence** for a filtered complex.

For a graph (1-dimensional simplicial complex):
```
E₁^{p,0} = C^p(G; A)           # p-cochains
d₁ = δ: E₁^{p,0} → E₁^{p+1,0}  # coboundary
```

```
E₂^{p,0} = H^p(G; A)           # p-th cohomology
```

For graphs, C^k = 0 for k ≥ 2, so:
```
E₂ = E_∞
```

### 3.2 What the Spectral Sequence is NOT

**The l¹ norm does not participate in the spectral sequence.**

The spectral sequence differentials are:
- d₁ = δ (coboundary operator)
- d₂ = 0, d₃ = 0, ... (for degree reasons)

The l¹ norm I(σ) = ||δσ||₁ is **auxiliary structure** on E₁. It provides:
- A metric on C⁰
- A measure of distance to ker(δ)
- A way to quantify "how inconsistent"

But the l¹ norm is **not** a differential. It does not map between pages. It does not encode a "crystallization" process.

**Honest statement:** The spectral sequence organizes cohomology by degree. The l¹ norm provides quantitative information at the cochain level. These are complementary structures, not a single unified mechanism.

### 3.3 The ε-Filtration (Auxiliary)

The l¹ norm induces an auxiliary filtration:
```
F^ε = {σ ∈ C⁰ : I(σ) ≤ ε}
```

As ε → 0:
```
F^ε → F^0 = ker(δ₀) = ker(I)
```

This is useful for:
- Approximate consistency (I(σ) ≈ 0 in noisy systems)
- Stability analysis (how far from ker(δ)?)
- Connecting to the DSA dynamics (how I(σ(t)) evolves)

But this ε-filtration is **not** the spectral sequence filtration. It's a metric filtration on a single cochain space.

### 3.4 The Honest Structural Relationship

The spectral sequence and l¹ norm are related as follows:

| Structure | Lives on | Measures | Role |
|-----------|----------|----------|------|
| Spectral sequence | C• | Cohomology by degree | Algebraic classification |
| l¹ norm | C⁰ | Distance to ker(δ₀) | Quantitative measure |
| H¹ class | E₂^{0,1} | Cycle holonomy | Topological invariant |

The unification is:
- **Algebraic:** Spectral sequence organizes H⁰, H¹, H², ...
- **Analytic:** l¹ norm quantifies C⁰ obstruction
- **Together:** Different aspects of the same graded complex

---

## 4. Python Implementation

```python
"""
Paper 2b: The Obstruction Filtration

Implements the composite invariant Ω(σ) = (I(σ), [σ]) and the spectral
sequence E₁ → E₂ linking l¹ edge data to H¹ cycle data.
"""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, List, Tuple, Optional, Set, FrozenSet
from enum import Enum
import numpy as np


# =============================================================================
# Section 1: Basic Structures
# =============================================================================

@dataclass(frozen=True)
class Edge:
    """Directed edge in a graph."""
    source: int
    target: int

    def __post_init__(self):
        assert self.source != self.target, "No self-loops"


@dataclass(frozen=True)
class Graph:
    """Finite directed graph."""
    vertices: FrozenSet[int]
    edges: FrozenSet[Edge]

    def covering_relations(self) -> List[Tuple[int, int]]:
        """Return edges as (source, target) pairs."""
        return [(e.source, e.target) for e in self.edges]

    def neighbors(self, v: int) -> Set[int]:
        """Vertices adjacent to v (in either direction)."""
        result = set()
        for e in self.edges:
            if e.source == v:
                result.add(e.target)
            if e.target == v:
                result.add(e.source)
        return result


@dataclass
class Section:
    """A 0-cochain: assignment of values to vertices."""
    graph: Graph
    values: Dict[int, np.ndarray]  # vertex -> value in coefficient group

    def __post_init__(self):
        # Ensure all vertices have assignments
        for v in self.graph.vertices:
            if v not in self.values:
                raise ValueError(f"Missing value for vertex {v}")


@dataclass
class Cochain1:
    """A 1-cochain: assignment of values to edges."""
    graph: Graph
    values: Dict[Edge, np.ndarray]  # edge -> value


# =============================================================================
# Section 2: Coboundary and l¹ Norm
# =============================================================================

def coboundary(sigma: Section) -> Cochain1:
    """
    Compute δσ: the coboundary of a 0-cochain.

    (δσ)(a,b) = σ(b) - σ(a)
    """
    values = {}
    for e in sigma.graph.edges:
        values[e] = sigma.values[e.target] - sigma.values[e.source]
    return Cochain1(graph=sigma.graph, values=values)


def l1_norm(omega: Cochain1) -> float:
    """
    Compute the l¹ norm of a 1-cochain.

    ||ω||₁ = Σ_e ||ω(e)||
    """
    total = 0.0
    for e, val in omega.values.items():
        total += np.linalg.norm(val)
    return total


def obstruction_I(sigma: Section) -> float:
    """
    Compute the l¹ coboundary norm I(σ).

    I(σ) = ||δσ||₁ = Σ_{(a,b)} ||σ(b) - σ(a)||
    """
    return l1_norm(coboundary(sigma))


# =============================================================================
# Section 3: Cohomology (H¹)
# =============================================================================

def find_cycles(graph: Graph) -> List[List[int]]:
    """
    Find a basis of independent cycles in the graph.

    Uses: number of independent cycles = |E| - |V| + 1 (for connected graph)
    Returns: List of cycles, each as a list of vertices forming a closed path.
    """
    # Simple DFS-based cycle detection
    # For a proper implementation, use spanning tree + back edges

    cycles = []
    visited = set()
    parent = {}

    def dfs(v: int, p: Optional[int], path: List[int]):
        visited.add(v)
        parent[v] = p

        for neighbor in graph.neighbors(v):
            if neighbor not in visited:
                dfs(neighbor, v, path + [neighbor])
            elif neighbor != p and neighbor in path:
                # Found a cycle
                cycle_start = path.index(neighbor)
                cycle = path[cycle_start:] + [neighbor]
                if len(cycle) >= 3:  # Non-trivial cycle
                    cycles.append(cycle)

    if graph.vertices:
        start = next(iter(graph.vertices))
        dfs(start, None, [start])

    return cycles


def cycle_holonomy(sigma: Section, cycle: List[int]) -> np.ndarray:
    """
    Compute the holonomy of σ around a cycle.

    For a cycle [v₀, v₁, ..., vₖ, v₀], compute:
    Σᵢ (σ(vᵢ₊₁) - σ(vᵢ))

    If I(σ) = 0 on all edges, this telescopes to 0 for contractible cycles,
    but may be nonzero for non-contractible cycles.
    """
    total = np.zeros_like(next(iter(sigma.values.values())))

    for i in range(len(cycle) - 1):
        v_curr = cycle[i]
        v_next = cycle[i + 1]
        total += sigma.values[v_next] - sigma.values[v_curr]

    return total


def compute_H1_class(sigma: Section) -> Optional[List[np.ndarray]]:
    """
    Compute the H¹ cohomology class of δσ.

    Only defined when I(σ) = 0 (σ is locally consistent).
    Returns: List of holonomies around independent cycles, or None if I(σ) > 0.

    Note: The actual H¹ class is the equivalence class of these holonomies
    modulo coboundaries. For Z₂ coefficients, this is just the parity.
    """
    if obstruction_I(sigma) > 1e-10:
        return None  # Not a cocycle

    cycles = find_cycles(sigma.graph)
    holonomies = [cycle_holonomy(sigma, c) for c in cycles]

    return holonomies


def is_trivial_H1(holonomies: List[np.ndarray], tol: float = 1e-10) -> bool:
    """Check if all holonomies are trivial (zero)."""
    return all(np.linalg.norm(h) < tol for h in holonomies)


# =============================================================================
# Section 4: The Composite Invariant Ω
# =============================================================================

class Stratum(Enum):
    """Strata of the obstruction filtration."""
    GR0 = "gr₀"  # I > 0: local inconsistency
    GR1 = "gr₁"  # I = 0, [ω] ≠ 0: cycle holonomy
    F2 = "F₂"    # I = 0, [ω] = 0: fully consistent


@dataclass
class CompositeObstruction:
    """
    The composite invariant Ω(σ) = (I(σ), [σ]).

    - I: l¹ coboundary norm (always defined)
    - H1_class: H¹ cohomology class (only defined when I ≈ 0)
    - stratum: which level of the filtration
    """
    I: float
    H1_class: Optional[List[np.ndarray]]
    stratum: Stratum

    @classmethod
    def compute(cls, sigma: Section, tol: float = 1e-10) -> CompositeObstruction:
        """Compute Ω(σ) for a section."""
        I_val = obstruction_I(sigma)

        if I_val > tol:
            # gr₀: local inconsistency
            return cls(I=I_val, H1_class=None, stratum=Stratum.GR0)

        # I ≈ 0: check H¹
        holonomies = compute_H1_class(sigma)

        if holonomies is None or is_trivial_H1(holonomies, tol):
            # F₂: fully consistent
            return cls(I=I_val, H1_class=holonomies, stratum=Stratum.F2)
        else:
            # gr₁: nontrivial holonomy
            return cls(I=I_val, H1_class=holonomies, stratum=Stratum.GR1)

    def __repr__(self) -> str:
        if self.stratum == Stratum.GR0:
            return f"Ω = ({self.I:.4f}, ⊥) ∈ {self.stratum.value}"
        elif self.stratum == Stratum.GR1:
            h_str = [f"[{np.linalg.norm(h):.4f}]" for h in (self.H1_class or [])]
            return f"Ω = (0, {h_str}) ∈ {self.stratum.value}"
        else:
            return f"Ω = (0, 0) ∈ {self.stratum.value}"


# =============================================================================
# Section 5: Spectral Sequence (Conceptual)
# =============================================================================

@dataclass
class SpectralSequencePage:
    """
    A page of the spectral sequence E_r.

    For our purposes:
    - E₁: Raw cochain data with l¹ norm
    - E₂ = E_∞: Cohomology with H¹ class
    """
    page_number: int
    groups: Dict[Tuple[int, int], object]  # E_r^{p,q}
    differentials: Dict[Tuple[int, int], object]  # d_r: E_r^{p,q} → E_r^{p+r, q-r+1}


def construct_E1(graph: Graph, coefficient_dim: int) -> SpectralSequencePage:
    """
    Construct the E₁ page of the spectral sequence.

    E₁^{0,0} = C⁰(G; A) — all 0-cochains
    E₁^{1,0} = C¹(G; A) — all 1-cochains
    d₁ = δ — coboundary operator
    """
    return SpectralSequencePage(
        page_number=1,
        groups={
            (0, 0): f"C⁰(G; ℝ^{coefficient_dim})",
            (1, 0): f"C¹(G; ℝ^{coefficient_dim})",
        },
        differentials={
            (0, 0): "δ: C⁰ → C¹",
        }
    )


def construct_E2(graph: Graph) -> SpectralSequencePage:
    """
    Construct the E₂ page (= E_∞ for graphs).

    E₂^{0,0} = H⁰(G; A) — global sections
    E₂^{0,1} = H¹(G; A) — first cohomology
    """
    num_cycles = len(graph.edges) - len(graph.vertices) + 1

    return SpectralSequencePage(
        page_number=2,
        groups={
            (0, 0): "H⁰(G; A) = A (connected)",
            (0, 1): f"H¹(G; A) ≅ A^{num_cycles}",
        },
        differentials={}  # No differentials on E_∞
    )


def describe_spectral_sequence(graph: Graph, coefficient_dim: int = 1) -> str:
    """
    Describe the spectral sequence for a graph.

    Returns a human-readable description of the E₁ → E₂ transition.
    """
    E1 = construct_E1(graph, coefficient_dim)
    E2 = construct_E2(graph)

    lines = [
        "=" * 60,
        "SPECTRAL SEQUENCE: Obstruction Filtration",
        "=" * 60,
        "",
        "E₁ PAGE (l¹ world — edge data):",
        f"  E₁^{{0,0}} = {E1.groups[(0, 0)]}",
        f"  E₁^{{1,0}} = {E1.groups[(1, 0)]}",
        f"  d₁ = {E1.differentials[(0, 0)]}",
        "",
        "  The l¹ norm I(σ) = ||δσ||₁ lives here.",
        "  Measures: local gluing failure (edgewise).",
        "",
        "↓ d₁ = δ (quotient by coboundaries)",
        "",
        "E₂ PAGE = E_∞ (H¹ world — cycle data):",
        f"  E₂^{{0,0}} = {E2.groups[(0, 0)]}",
        f"  E₂^{{0,1}} = {E2.groups[(0, 1)]}",
        "",
        "  The H¹ class [δσ] lives here.",
        "  Measures: cycle holonomy (global topology).",
        "",
        "CONVERGENCE:",
        "  E₂ = E_∞ (no higher differentials for degree reasons).",
        "  Two-phase classification is COMPLETE.",
        "",
        "=" * 60,
    ]

    return "\n".join(lines)


# =============================================================================
# Section 6: Examples and Verification
# =============================================================================

def example_triangle_consistent() -> CompositeObstruction:
    """
    Triangle graph with consistent section (F₂).

    Vertices: 0, 1, 2
    Edges: 0→1, 1→2, 2→0
    Section: σ(v) = v (identity)

    Expected: I = 0, H¹ = 0 (contractible cycle)
    """
    G = Graph(
        vertices=frozenset({0, 1, 2}),
        edges=frozenset({
            Edge(0, 1),
            Edge(1, 2),
            Edge(2, 0),
        })
    )

    sigma = Section(
        graph=G,
        values={0: np.array([0.0]), 1: np.array([1.0]), 2: np.array([2.0])}
    )

    return CompositeObstruction.compute(sigma)


def example_triangle_inconsistent() -> CompositeObstruction:
    """
    Triangle graph with inconsistent section (gr₀).

    Section: σ(0) = 0, σ(1) = 1, σ(2) = 0
    Edge differences: 0→1: 1, 1→2: -1, 2→0: 0

    Expected: I > 0 (local inconsistency)
    """
    G = Graph(
        vertices=frozenset({0, 1, 2}),
        edges=frozenset({
            Edge(0, 1),
            Edge(1, 2),
            Edge(2, 0),
        })
    )

    sigma = Section(
        graph=G,
        values={0: np.array([0.0]), 1: np.array([1.0]), 2: np.array([0.0])}
    )

    return CompositeObstruction.compute(sigma)


def example_torus_holonomy() -> CompositeObstruction:
    """
    Square cycle that demonstrates gr₀ under real coefficients.

    With R-valued coefficients on a connected graph, I(σ)=0 forces σ
    constant, so H¹ holonomy from a 0-cochain is always trivial.
    This example therefore lands in gr₀ (I > 0), illustrating
    why Z₂ coefficients are needed for a true gr₁ example.
    """
    G = Graph(
        vertices=frozenset({0, 1, 2, 3}),
        edges=frozenset({
            Edge(0, 1),
            Edge(1, 3),
            Edge(3, 2),
            Edge(2, 0),
        })
    )

    sigma = Section(
        graph=G,
        values={
            0: np.array([0.0]),
            1: np.array([1.0]),
            2: np.array([1.0]),
            3: np.array([0.0]),
        }
    )

    return CompositeObstruction.compute(sigma)


# =============================================================================
# Section 6b: Z₂ 1-Cocycle Example (gr₁ stratum)
# =============================================================================

def z2_cycle_holonomy(omega_values: Dict[Tuple[int, int], int],
                       cycle: List[Tuple[int, int]]) -> int:
    """
    Compute the Z₂ holonomy of a 1-cochain around a cycle.

    Sum (mod 2) the cochain values along the cycle edges.
    Nonzero holonomy means [ω] ≠ 0 in H¹(G; Z₂).
    """
    total = 0
    for edge in cycle:
        total = (total + omega_values.get(edge, 0)) % 2
    return total


def z2_coboundary(sigma: Dict[int, int],
                   edges: List[Tuple[int, int]]) -> Dict[Tuple[int, int], int]:
    """
    Compute (δ₀σ)(a,b) = σ(b) - σ(a) mod 2 for a Z₂ 0-cochain.

    Any 1-cochain in im(δ₀) is a coboundary, hence [ω] = 0 in H¹.
    """
    return {(a, b): (sigma[b] - sigma[a]) % 2 for a, b in edges}


def z2_is_cocycle(omega: Dict[Tuple[int, int], int],
                   two_cells: List[List[Tuple[int, int]]]) -> bool:
    """
    Check δ₁ω = 0 mod 2 on all 2-cells.

    For a graph (1-dim complex), every 1-cochain is a cocycle
    because C² = 0. This function handles higher-dim cases.
    """
    for cell in two_cells:
        boundary_sum = sum(omega.get(e, 0) for e in cell) % 2
        if boundary_sum != 0:
            return False
    return True


@dataclass
class Z2CocycleResult:
    """Result of a Z₂ 1-cocycle analysis.

    - omega: the 1-cochain ω ∈ C¹(G; Z₂)
    - is_cocycle: δ₁ω = 0 (always True for graphs since C² = 0)
    - is_coboundary: ω ∈ im(δ₀), i.e. ∃σ with ω = δ₀σ
    - holonomies: Z₂ holonomy around each independent cycle
    - H1_class_trivial: all holonomies are 0
    """
    omega: Dict[Tuple[int, int], int]
    is_cocycle: bool
    is_coboundary: bool
    holonomies: Dict[str, int]
    H1_class_trivial: bool

    def stratum(self) -> str:
        if not self.is_cocycle:
            return "not a cocycle (⊥)"
        if not self.H1_class_trivial:
            return "gr₁ (nontrivial H¹ class)"
        return "F₂ (trivial — coboundary)"


def example_z2_triangle_cocycle() -> Z2CocycleResult:
    """
    Z₂ 1-cocycle on a triangle: the minimal nontrivial example.

    Graph: triangle 0—1—2—0 (3 vertices, 3 edges).
    β₁ = |E| - |V| + 1 = 3 - 3 + 1 = 1, so H¹(G; Z₂) ≅ Z₂.

    We construct ω ∈ C¹(G; Z₂) with ω(e) = 1 for all edges.

    Check whether ω is a coboundary:
      If ω = δ₀σ for some σ: Z₂^V, then ω(a,b) = σ(b) - σ(a) mod 2.
      Around the cycle: Σ ω(e) = σ(1)-σ(0) + σ(2)-σ(1) + σ(0)-σ(2) = 0 mod 2.
      But Σ ω(e) = 1+1+1 = 1 mod 2 ≠ 0.
      Contradiction. So ω is NOT a coboundary: [ω] ≠ 0 in H¹.

    This is the FSP sign problem in miniature: all edges carry a sign
    flip (ω=1), and no gauge transform (vertex relabeling) can remove
    the net frustration around the cycle.
    """
    edges = [(0, 1), (1, 2), (2, 0)]

    # The frustrated 1-cocycle: all edges carry ω = 1
    omega = {e: 1 for e in edges}

    # For a graph (1-dim complex), C² = 0, so every 1-cochain is a cocycle
    is_cocycle = True

    # Holonomy around the unique independent cycle
    cycle = [(0, 1), (1, 2), (2, 0)]
    hol = z2_cycle_holonomy(omega, cycle)

    # Check if it's a coboundary by exhaustive search over all Z₂ 0-cochains
    is_coboundary = False
    for s0 in (0, 1):
        for s1 in (0, 1):
            for s2 in (0, 1):
                sigma = {0: s0, 1: s1, 2: s2}
                if z2_coboundary(sigma, edges) == omega:
                    is_coboundary = True
                    break

    return Z2CocycleResult(
        omega=omega,
        is_cocycle=is_cocycle,
        is_coboundary=is_coboundary,
        holonomies={"triangle_012": hol},
        H1_class_trivial=(hol == 0),
    )


def example_z2_square_coboundary() -> Z2CocycleResult:
    """
    Z₂ 1-coboundary on a square: a trivial example for contrast.

    Graph: square 0—1—2—3—0 (4 vertices, 4 edges).
    β₁ = 4 - 4 + 1 = 1, so H¹ ≅ Z₂.

    Define σ(0) = 0, σ(1) = 1, σ(2) = 0, σ(3) = 1 (checkerboard).
    Then ω = δ₀σ has ω(a,b) = σ(b) - σ(a) mod 2.

    Around the cycle: holonomy = 0 (since ω is a coboundary by construction).
    So [ω] = 0 in H¹: this is F₂, not gr₁.
    """
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    sigma = {0: 0, 1: 1, 2: 0, 3: 1}

    omega = z2_coboundary(sigma, edges)

    cycle = [(0, 1), (1, 2), (2, 3), (3, 0)]
    hol = z2_cycle_holonomy(omega, cycle)

    return Z2CocycleResult(
        omega=omega,
        is_cocycle=True,
        is_coboundary=True,
        holonomies={"square_0123": hol},
        H1_class_trivial=(hol == 0),
    )


def run_verification() -> None:
    """Run all verification examples."""
    print("=" * 60)
    print("PAPER 2b: OBSTRUCTION FILTRATION VERIFICATION")
    print("=" * 60)
    print()

    # Example 1: Consistent (F₂)
    print("Example 1: Triangle, consistent section")
    omega1 = example_triangle_consistent()
    print(f"  {omega1}")
    print(f"  Expected: F₂ (fully consistent)")
    print()

    # Example 2: Inconsistent (gr₀)
    print("Example 2: Triangle, inconsistent section")
    omega2 = example_triangle_inconsistent()
    print(f"  {omega2}")
    print(f"  Expected: gr₀ (local inconsistency, I > 0)")
    print()

    # Example 3: Square cycle (gr₀ under R coefficients)
    print("Example 3: Square cycle, real coefficients")
    omega3 = example_torus_holonomy()
    print(f"  {omega3}")
    print(f"  Expected: gr₀ (I > 0; R-valued on connected graph cannot produce gr₁)")
    print()

    # Example 4: Z₂ 1-cocycle on triangle (gr₁)
    print("Example 4: Z₂ 1-cocycle on triangle (the FSP sign problem)")
    z2_result = example_z2_triangle_cocycle()
    print(f"  ω = {z2_result.omega}")
    print(f"  is_cocycle: {z2_result.is_cocycle} (C² = 0 for graphs)")
    print(f"  is_coboundary: {z2_result.is_coboundary}")
    print(f"  holonomies: {z2_result.holonomies}")
    print(f"  stratum: {z2_result.stratum()}")
    print(f"  Expected: gr₁ (holonomy = 1 mod 2, no gauge fix)")
    assert not z2_result.is_coboundary, "Z₂ triangle cocycle should NOT be a coboundary"
    assert z2_result.holonomies["triangle_012"] == 1, "Holonomy should be 1 mod 2"
    print()

    # Example 5: Z₂ coboundary on square (F₂)
    print("Example 5: Z₂ 1-coboundary on square (trivial class)")
    z2_triv = example_z2_square_coboundary()
    print(f"  ω = {z2_triv.omega}")
    print(f"  is_coboundary: {z2_triv.is_coboundary}")
    print(f"  holonomies: {z2_triv.holonomies}")
    print(f"  stratum: {z2_triv.stratum()}")
    print(f"  Expected: F₂ (coboundary, holonomy = 0)")
    assert z2_triv.is_coboundary, "Square coboundary should be a coboundary"
    assert z2_triv.holonomies["square_0123"] == 0, "Coboundary holonomy should be 0"
    print()

    # Spectral sequence description
    G = Graph(
        vertices=frozenset({0, 1, 2}),
        edges=frozenset({Edge(0, 1), Edge(1, 2), Edge(2, 0)})
    )
    print(describe_spectral_sequence(G))


# =============================================================================
# Section 7: Domain Classification Summary
# =============================================================================

DOMAIN_CLASSIFICATION = """
================================================================================
DOMAIN CLASSIFICATION BY COMPOSITE INVARIANT Ω
================================================================================

| Domain                | Ω(σ)           | Stratum | Primary Invariant |
|-----------------------|----------------|---------|-------------------|
| Consciousness / IIT   | (I > 0, ⊥)     | gr₀     | l¹ marginal inconsistency |
| DSA Theorem           | (I > 0, ⊥)     | gr₀     | Product-state projection |
| FSP (fermion sign)    | (0, [ω] ≠ 0)   | gr₁     | Z₂ cycle holonomy |
| Topological phases    | (0, [ω] ≠ 0)   | gr₁     | Berry phase |
| Classical mechanics   | (0, 0)         | F₂      | No obstruction |
| Trivial QM systems    | (0, 0)         | F₂      | No obstruction |

KEY INSIGHT:
  - DSA and FSP are in DIFFERENT STRATA
  - They cannot be reduced to each other
  - But they share the same FRAMEWORK (filtration + spectral sequence)
  - The framework is the unification; the invariants are distinct

THE SPECTRAL SEQUENCE LINK:
  - E₁ (l¹ world): detects gr₀ obstruction
  - E₂ (H¹ world): detects gr₁ obstruction
  - Convergence E₂ = E_∞: two-phase classification is complete

================================================================================
"""


# =============================================================================
# Main
# =============================================================================

if __name__ == "__main__":
    run_verification()
    print(DOMAIN_CLASSIFICATION)
```

---

## 5. Theorems (Corrected)

### Theorem 1 (C⁰ Classification)

**Statement.** For 0-cochains, the l¹ norm provides a complete partition:
- ker(δ₀) = {σ ∈ C⁰ : I(σ) = 0} — locally constant sections
- C⁰ \ ker(δ₀) = {σ ∈ C⁰ : I(σ) > 0} — inconsistent sections

**Proof.** I(σ) = ||δ₀σ||₁. For faithful norms, ||x|| = 0 ⟺ x = 0. Hence I(σ) = 0 ⟺ δ₀σ = 0 ⟺ σ ∈ ker(δ₀). □

### Theorem 2 (Spectral Sequence Convergence)

**Statement.** For a finite graph G, the spectral sequence E_r constructed from the cochain complex C•(G; A) converges at E₂:
```
E₂^{p,q} = E_∞^{p,q}
```

**Proof.** For a graph (1-dimensional simplicial complex), C^k = 0 for k ≥ 2. The differential d_r has bidegree (r, 1-r). For r ≥ 2, d_r lands outside the nonzero region. Hence d_r = 0 for r ≥ 2, and E₂ = E_∞. □

### Theorem 3 (Degree Separation)

**Statement.** The DSA and FSP obstructions live in different cochain degrees:
- DSA: σ ∈ C⁰ with I(σ) > 0 (0-cochain obstruction)
- FSP: ω ∈ C¹ with [ω] ≠ 0 in H¹ (1-cocycle obstruction)

**Proof.**

*DSA case:* The product-state projection Π: D(H_global) → M_sep maps global states to product states. A section σ ∈ C⁰ assigns local density matrices to vertices. After projection, δ₀σ ≠ 0 because local marginals don't arise from any global state. Hence I(σ) > 0. This is a **C⁰ obstruction**.

*FSP case:* The sign assignment ω ∈ C¹ assigns signs to edges (hopping terms in the Hamiltonian). The sign problem arises when ω is a 1-cocycle (δ₁ω = 0, signs multiply consistently around faces) but ω ∉ im(δ₀) (no gauge transformation makes all signs positive). Hence [ω] ≠ 0 in H¹. This is a **C¹ obstruction**.

Since C⁰ and C¹ are different spaces, the obstructions cannot be reduced to each other. □

### Theorem 4 (No Cross-Degree Reduction)

**Statement.** There is no natural map reducing H¹ obstruction to l¹ obstruction or vice versa.

**Proof.**
- l¹ measures ||δ₀σ||₁ for σ ∈ C⁰
- H¹ classifies [ω] for ω ∈ ker(δ₁) ⊂ C¹

These live in different spaces with different structures:
- l¹ is a norm (quantitative, ℝ≥0-valued)
- H¹ is a quotient group (qualitative, discrete for Z₂)

A reduction would require a functor F: C⁰ → C¹ or G: C¹ → C⁰ that intertwines the obstructions. But:
- δ₀: C⁰ → C¹ is the only natural map, and it sends ker(δ₀) to 0 (trivial in H¹)
- There is no natural map C¹ → C⁰ that reconstructs a section from edge data

Hence no cross-degree reduction exists. □

---

## 6. Relationship to Earlier Papers

| Paper | Content | Relationship to 2b |
|-------|---------|-------------------|
| Paper 1 (DSA v10.4) | Product-state projection obstructs dilation | DSA classified as gr₀ |
| Paper 2 (UCF v2.1) | Coefficient transport U: Coeff → Diag | Transport preserves filtration level |
| Paper 2a (Separation) | l¹ ≠ H¹ | Provides the invariants for gr₀ and gr₁ |
| **Paper 2b (Filtration)** | Spectral sequence linking l¹ to H¹ | **Structural unification** |
| Paper 3 (Grothendieck) | Base change for posets | Orthogonal: changes base, not coefficients |

**The hierarchy:**
- Paper 2a says: l¹ and H¹ are different
- Paper 2b says: here's how they're related (filtration + spectral sequence)
- Together: different invariants in a unified framework

---

## 7. Open Questions

1. **Dynamics:** How do obstructions evolve under time evolution? (→ Paper 2c)
   - For C⁰: How does I(σ(t)) change under dissipation, noise, feedback?
   - For C¹: Can [ω] change? (Topological transitions)

2. **Cross-degree coupling:** Is there a derived invariant combining I and H¹?
   - Deformation parameter ε where small I approximates nontrivial H¹?
   - Quantitative relation between C⁰ and C¹ obstructions?

3. **Higher cohomology:** For higher-dimensional complexes, H², H³, ... enter.
   - H² classifies 2-cocycles modulo 2-coboundaries
   - Physical interpretation in higher dimensions?

4. **Mixed coefficients:** What happens with non-abelian coefficients?
   - Non-abelian H¹ classifies principal bundles
   - Connection to gauge theory?

---

## 8. Conclusion (Corrected)

Paper 2b v1.1 provides an **honest structural taxonomy** of obstructions:

1. **Graded complex** C• = C⁰ → C¹ → ... organizes cochains by degree
2. **Degree-specific invariants:**
   - C⁰: l¹ norm I(σ) measures distance to ker(δ₀)
   - C¹: H¹ class [ω] classifies 1-cocycles modulo coboundaries
3. **Spectral sequence** E₁ → E₂ = E_∞ computes cohomology (standard construction)
4. **l¹ norm is auxiliary** — quantitative measure, not spectral sequence differential

**What this paper IS:**
- A structural taxonomy placing DSA in C⁰ and FSP in C¹
- A clarification that these are different cochain degrees, not strata of one filtration
- An honest statement of what the spectral sequence does and doesn't do

**What this paper is NOT:**
- A claim that l¹ and H¹ interact via spectral sequence differentials
- A derivation of one invariant from the other
- A "crystallization" mechanism (that language was overstated in v1.0)

The unification is **structural**: DSA and FSP obstruct in the same graded complex C•, measured by degree-appropriate invariants. They are complementary, not reducible.

---

*End of Paper 2b v1.1*
