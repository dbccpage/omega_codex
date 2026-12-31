# Cheat Sheet: Lesson 1 Finale (Sections 1.17–1.24)

## Planes, Bits, Intrinsicness, and Why Physics Uses Triangles

---

## 1. The Simplex Hierarchy (3D Rigidity)

| Dimension | Simplex | Nodes | Edges | DOF Formula |
|-----------|---------|-------|-------|-------------|
| 2D | Triangle | 3 | 3 | 2(3) - 3 - 3 = 0 |
| 3D | Tetrahedron | 4 | 6 | 3(4) - 6 - 6 = 0 |
| 4D | 5-cell | 5 | 10 | 4(5) - 10 - 10 = 0 |
| nD | n-simplex | n+1 | n(n+1)/2 | Always 0 |

**The simplex is the minimal rigid structure in every dimension.**

---

## 2. Three Points Define a Plane

**Cross product construction:**
$$\mathbf{n} = (\mathbf{B} - \mathbf{A}) \times (\mathbf{C} - \mathbf{A})$$

**Plane equation:**
$$\mathbf{n} \cdot (\mathbf{P} - \mathbf{A}) = 0$$

### Two Different "3"s — Don't Confuse!

| The "3" | What it counts |
|---------|----------------|
| Plane parameters | 2 (normal direction) + 1 (distance) = 3 |
| Triangle shape DOF | 9 coords - 6 rigid motions = 3 edge lengths |

**These are DIFFERENT quantities with the same number!**

---

## 3. Bits of a Triangle (Finite Precision)

$$\text{Bits per edge} = \log_2\left(\frac{L_{\max}}{\varepsilon}\right)$$

**Example:** L_max = 1 m, ε = 10⁻⁶ m
- Bits per edge ≈ 20
- Total ≈ **60 bits** for shape

**Orientation:** +1 bit (CW vs CCW) **only if** vertices are labeled/ordered

---

## 4. The Constraint Cone

Valid triangles satisfy:
$$a + b > c, \quad b + c > a, \quad c + a > b$$

This carves out a **cone** in (a, b, c) space:
- Inside cone: valid triangles
- Boundary: degenerate (zero area)
- Outside: impossible

---

## 5. Intrinsic vs Extrinsic

| Intrinsic (belongs to triangle) | Extrinsic (depends on embedding) |
|--------------------------------|----------------------------------|
| Edge lengths (a, b, c) | Vertex coordinates |
| Angles (α, β, γ) | "Which way is up" |
| Area | Position of centroid |
| Perimeter | Orientation in space |

**Physics principle:** Prefer intrinsic statements.

---

## 6. Regge Calculus (Spacetime as Triangles)

| Triangle Concept | Spacetime Analog |
|------------------|------------------|
| Edge lengths | Gravitational field (metric) |
| Angle deficit at vertex | Curvature |
| Flat interior | Each simplex is locally flat |
| Triangulation | Discretized spacetime |

**Key insight:** Curvature = angle deficit = Σθ - 2π at a vertex

*(This is Regge's discretized model — a computational tool.)*

---

## 7. The Deep Why: Triangle as Interface

| From → To | Triangle Role |
|-----------|---------------|
| Combinatorics → Geometry | 3 nodes + 3 edges → shape |
| Discrete → Continuous | Finite bits → smooth properties |
| Local → Global | Edge lengths → angles, area |
| Relational → Spatial | Constraints → embedding |

**"The triangle is where counting becomes measuring."**

---

## 8. Complete Lesson 1 Summary

| Part | Sections | Core Idea |
|------|----------|-----------|
| I. Foundations | 1–8 | Minimal closed relational structure |
| II. Math of Turn | 9–14 | Angles, area, curvature from edges |
| III. Rigidity | 15–18 | Minimally rigid, informationally closed |
| IV. Information | 19–24 | Exactly enough — no more, no less |

---

## Master Formula Reference

| Concept | Formula |
|---------|---------|
| Triangle inequality | a + b > c (all pairs) |
| Law of Cosines | cos θ = (a² + b² - c²) / 2ab |
| Heron's formula | Area = √[s(s-a)(s-b)(s-c)] |
| Angle sum (flat) | θ_A + θ_B + θ_C = π |
| Curvature | K ≈ (Σθ - π) / Area |
| 2D rigidity | DOF = 2n - e - 3 |
| 3D rigidity | DOF = 3n - e - 6 |
| Bits per edge | log₂(L_max / ε) |

---

## The One-Liner

> **Three edges, zero DOF, ~60 bits. That's enough to encode a complete geometry — and to discretize spacetime itself.**

---

*End of Lesson 1 Cheat Sheet*
