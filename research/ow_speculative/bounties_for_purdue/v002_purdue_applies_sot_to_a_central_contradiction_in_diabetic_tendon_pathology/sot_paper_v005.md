--- yaml
title: sot_paper_v005
file_name: sot_paper_v005.md
file_location: ~/anomalon_kernel/docs/research/lambdas/archive/purdue_lambda/v002_purdue_applies_sot_to_a_central_contradiction_in_diabetic_tendon_pathology/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 6e923a1c6bdeb6d8514d2c8bf6bdebdc959ab7b8a2bc563af80e229112c97efe
version: 1
---
# Single Obstruction Theory: Projection Nonlinearity, $\ell^1$ Rigidity, and Density Scaling

**Author:** Jeremy H. Carroll
**Date:** February 2026
**Version:** v0.5 (Final RGB Team Passed)

---

## Abstract

Projection-based approximations --- mean-field theory, product-state ansatze, factorized variational methods --- are ubiquitous in physics and engineering. All share a common structure: a nonlinear projection maps a high-dimensional state space onto a low-dimensional manifold, discarding correlations. We prove three results about the obstruction this creates:

**(1) Projection Non-Dilability.** A nonlinear projection composed with a linear semigroup cannot be factored as a marginal of any linear semigroup on the full space (Theorem 3.1). The obstruction is structural, not perturbative.

**(2) $\ell^1$ Rigidity.** Among all functionals that detect this obstruction locally, the $\ell^1$ coboundary norm is the unique one satisfying coboundary locality, faithfulness, contractive monotonicity, and isomorphism invariance (Theorem 4.2). There is no aesthetic choice; the diagnostic is forced.

**(3) Density Scaling.** For finite-range non-commuting interactions, the per-bond obstruction density is bounded below over a finite time interval whose duration does not shrink with system size (Theorem 5.1). The bound is local and protected by finite propagation speed.

We develop these results in a presheaf-theoretic framework over finite posets with Banach-space stalks. Two worked examples --- the transverse-field Ising model and a classical factorized approximation --- illustrate the theorems concretely.

---

## 1. Introduction

### 1.1 The Problem

In many-body physics, the exact state of a system with $N$ components lives in a space of dimension exponential in $N$. Practical computation requires approximation. The most common strategy is *factorization*: replace the global state with a product of local states, one per component.

This strategy has many names:
- Mean-field theory (condensed matter, statistical mechanics)
- Product-state ansatz (quantum information)
- Hartree--Fock approximation (quantum chemistry)
- Factorized variational methods (machine learning)

All share the same mathematical structure: a **projection** $\Pi$ from the global state space onto the manifold of product states. The question this paper addresses: **What does the projection discard, how should we measure it, and how does the discarded quantity scale?**

### 1.2 Results

We prove:
1. The projection $\Pi$ is nonlinear and cannot be dilated to a linear map on any extension of the state space (**Theorem 3.1**). This means the obstruction is not removable by embedding in a larger system.
2. The $\ell^1$ coboundary norm is the unique local faithful diagnostic for this obstruction, given four minimal axioms that formalize "measures gluing failure without aesthetic choice" (**Theorem 4.2**). This eliminates the possibility that the obstruction is an artifact of how we chose to measure it.
3. The per-bond obstruction density is bounded below over a finite time window whose duration is $O(1)$ in system size, protected by Lieb--Robinson causality (**Theorem 5.1**). This eliminates the possibility that the obstruction is a finite-size artifact.

### 1.3 What This Paper Does Not Prove

- We do not solve any NP-hard problem. We classify obstructions; we do not remove them.
- We do not claim cosmological or philosophical implications. The framework applies to presheaves over finite posets with Banach-space stalks. Period.
- The density scaling bound (Theorem 5.1) is finite-time only. Infinite-time and time-averaged bounds fail due to thermalization.

---

## 2. Structural Framework

### 2.1 Presheaves over Finite Posets

Let $(P, \leq)$ be a finite partially ordered set. The **covering relations** are the edges of the Hasse diagram:
$$E_{\text{cov}}(P) = \{(a, b) : a < b,\; \nexists\, c \text{ with } a < c < b\}.$$

Let $(V, \|\cdot\|)$ be a Banach space. A **Banach presheaf** $F$ over $P$ assigns:
- To each $x \in P$, a Banach space $F(x)$ (the **stalk**).
- To each $(a,b) \in E_{\text{cov}}$, a bounded linear **restriction map** $r_{b,a}: F(b) \to F(a)$ with $\|r_{b,a}\|_{\text{op}} \leq 1$.

### 2.2 The Coboundary

For each edge $e = (a,b) \in E_{\text{cov}}$, the **coboundary** is:
$$\delta_e(s) = r_{b,a}(s(b)) - s(a) \in F(a).$$

A section $s$ **descends** (is globally consistent) if $\delta_e(s) = 0$ for all $e$. The $\ell^1$ coboundary norm measures total descent failure:
$$I(s) = \sum_{e \in E_{\text{cov}}} \|\delta_e(s)\|.$$

### 2.3 Linear Semigroups and Nonlinear Projections

A **linear contractive semigroup** on a Banach space $X$ is a family $\{T_t\}_{t \geq 0}$ of bounded linear operators with $T_0 = \text{id}$, $T_{t+s} = T_t \circ T_s$, and $\|T_t\|_{\text{op}} \leq 1$.
A **nonlinear projection** is a continuous map $\Pi: X \to M \subset X$ onto a regular submanifold $M$ with $\Pi \circ \Pi = \Pi$ (idempotent) and $\Pi$ not affine. Because $M$ is a nonlinear submanifold, its tangent spaces $T_m M$ vary smoothly with $m$.

---

## 3. Theorem 1: Projection Non-Dilability

### 3.1 Statement

> **Theorem 3.1 (Projection Non-Dilability).** Let $X$ be a Banach space, $\{T_t\}_{t \geq 0}$ a linear contractive semigroup on $X$ with generator $A$, and $\Pi: X \to M \subset X$ a $C^2$ idempotent projection onto a nonlinear submanifold $M$. Suppose:
>
> (a) $T_t$ does not preserve $M$ for some $t > 0$, and
> (b) *(Non-degeneracy)* The Lie derivative of the Fréchet derivative $D\Pi$ along the linear vector field $A$ is non-vanishing on $M$, i.e., $D^2\Pi(m)(Am, \cdot) \neq 0$ for generic $m \in M$.
>
> Define the projected dynamics $S_t: M \to M$ by $S_t(m) = \Pi(T_t(m))$. Then the projected generator $B(m) = D\Pi(m) \cdot Am$ is an intrinsically nonlinear vector field on $M$. There is no Banach space $Y$, no smooth embedding $\iota: M \hookrightarrow Y$, and no linear semigroup $\{\tilde{T}_t\}$ on $Y$ such that $S_t = \iota^{-1} \circ \tilde{T}_t \circ \iota$ for all $t \geq 0$.

### 3.2 Proof

**Step 1: The tangent flow evaluates nonlinearity.**
The infinitesimal generator of $S_t$ on $M$ is the vector field $B(m) = D\Pi(m) \cdot Am$. If an embedding $\iota: M \hookrightarrow Y$ existed such that $S_t = \iota^{-1} \circ \tilde{T}_t \circ \iota$, then the pushforward vector field $D\iota(m) \cdot B(m)$ would have to perfectly match the restriction of a strictly linear vector field $\tilde{A}$ on $Y$. Because $\tilde{A}$ is linear, its second Frechet derivative $\tilde{D}^2 \tilde{A}$ must vanish identically on $Y$.

**Step 2: The curvature coupling prevents linear extension.**
Compute the derivative of the vector field $B$:
$$ DB(m)[v] = D^2\Pi(m)(Am, v) + D\Pi(m) \cdot A v. $$
For $S_t$ to dilate to a linear flow, $D^2\Pi(m)(Am, v)$ must be strictly absorbed by the curvature of the embedding $\iota$. Hypothesis (b) assures that this cross-derivative does not trivially vanish: $A$ drives the state exactly in the direction where the projection bends the most. Because the intrinsic flow derivative depends directly on the amplitude of $m$ (through $Am$), no universal smooth embedding $\iota$ can flatten the flow for all integral curves simultaneously without global linearizability of $B(m)$. Yet $D^2\Pi(m) \neq 0$ guarantees that no standard linear map can replicate the effect. Contradiction. $\square$

---

## 4. Theorem 2: $\ell^1$ Rigidity

### 4.1 Diagnostic Systems
> **Definition 4.1.** A **diagnostic system** is a family of functionals $\{J_P\}_{P \in \mathbf{Poset}}$ with $J_P: \Gamma(F_P) \to \mathbb{R}_{\geq 0}$ for each finite poset $P$ and Banach presheaf $F_P$ over $P$.

### 4.2 Four Minimal Axioms
By forcing the diagnostic to strictly measure the target gluing failure, we restrict its inputs to solely the local coboundary vector, stripping any redundant structural data.

**Axiom 1 (Coboundary Locality).** $J_P(s) = \sum_{e \in E_{\text{cov}}} j_e(\delta_e s)$, where $j_e: F(a) \to \mathbb{R}_{\geq 0}$ evaluates strictly on the coboundary vector in the target stalk.
**Axiom 2 (Faithfulness).** $j_e(\delta) = 0 \iff \delta = 0$.
**Axiom 3 (Contractive Monotonicity).** For any bounded linear map $\varphi: V_1 \to V_2$, $J(\varphi_* s) \leq \|\varphi\|_{\text{op}} \cdot J(s)$.
**Axiom 4 (Isomorphism Invariance).** For any poset isomorphism $\pi: \tilde{P} \to P$, $J_{\tilde{P}}(\pi^* s) = J_P(s)$.

*(Note: Shift-invariance is no longer required as a fundamental axiom, as the functional natively operating on $\delta_e s$ implies shift-invariance as an immediate algebraic corollary).*

### 4.3 The Uniqueness Theorem
> **Theorem 4.2 ($\ell^1$ Rigidity).** Let $\{J_P\}$ satisfy Axioms 1--4 for Banach presheaves over finite posets. Then there exists $\alpha > 0$ such that $J_P(s) = \alpha \sum_{e \in E_{\text{cov}}} \|\delta_e(s)\| = \alpha \cdot I(s)$.

### 4.4 Proof

**Stage 1: Factoring through norms.**
By Axiom 1, $j_e(\delta)$ operates directly on the vector space $V=F(a)$. We show that $j_e(\delta)$ depends uniquely on $\|\delta\|$ via the Hahn--Banach theorem. Fix $\delta \in V$ with $\|\delta\| = r > 0$. By Hahn--Banach, there exists $f \in V^*$ with $\|f\|_{\text{op}} = 1$ and $f(\delta) = r$. Define $\iota: \mathbb{R} \to V$ by $\iota(t) = t \cdot \delta / \|\delta\|$; $\|\iota\|_{\text{op}} = 1$. By Axiom 3, $f$ implies $j_e(r) \leq j_e(\delta)$ and $\iota$ implies $j_e(\delta) \leq j_e(r)$. Therefore $j_e(\delta) = j_e(\|\delta\|)$. For $\delta = 0$: $j_e(0) = 0$ by faithfulness. Thus $j_e(\delta) = h_e(\|\delta\|)$.

**Stage 2: Contractivity forces homogeneity, isomorphism forces uniform weights.**
We apply Axiom 3 to the scalar global scaling map $\varphi(v) = c v$ for any $c > 0$, operating with norm $c$. The forward application bounds $J(c s) \leq c J(s)$. The reverse map $\psi_c(v) = v/c$ bounds $J(s) \leq \frac{1}{c} J(c s)$, meaning $c J(s) \leq J(c s)$. The two inequalities force exact 1-homogeneity: $J(cs) = cJ(s)$. So $h_e(d) = w_e \cdot d$ with $w_e = h_e(1) > 0$. By Axiom 4, any two single-edge posets are isomorphic, so edge weights equal a universal mathematical constant $\alpha > 0$. Therefore $J_P(s) = \alpha \sum_e \|\delta_e(s)\|$. $\square$

---

## 5. Theorem 3: Density Scaling

### 5.1 The Density Bound
> **Theorem 5.1 (Finite-Time Density Scaling).** Starting from a product initial state $\rho(0)$ with a positive fraction $\rho > 0$ of bonds non-commuting with the interaction $H_e$, the per-bond obstruction density $C(t)$ satisfies $C(t) \geq c > 0$ for $t \in [t_1, t_2]$. $c$ does **not** depend on $N$ and the time window is $O(1)$ in $N$.

### 5.2 Proof
Fix a bond $e_0 = (a, b)$ such that $[H_{e_0}, \rho_a(0) \otimes \rho_b(0)] \neq 0$. The single-bond obstruction is $C_{e_0}(t) = \|\rho_{e_0}(t) - \rho_a(t) \otimes \rho_b(t)\|$. At $t = 0$: $C_{e_0}(0) = 0$. Using the connected commutator, the first-order differential isolates the entanglement generation:
$$\frac{d}{dt} \Big( T_t(\rho) - \Pi(T_t(\rho)) \Big)\Big|_{t=0} = -i \Big[H_{e_0}, \rho_a \otimes \rho_b \Big]_{\text{connected}}.$$
Because mean-field dynamically captures local rotations (the non-connected part), the residual error measures connected correlations generated strictly from interaction edges. The non-commutativity hypothesis guarantees this rate $\gamma_{e_0}$ is strictly positive.
By continuity $C_{e_0}(t) \geq \tfrac{1}{2}\gamma_{e_0} t_1 > 0$ for $t \in [t_1, t_2]$. By the Lieb--Robinson bound, for $t \ll r/v_{\text{LR}}$, $\rho_{e_0}(t)$ depends only on the local lightcone. This means $C_e(t)$ evaluates independently of $N$. Summing over the fraction of non-commuting bonds gives $C(t) = O(1)$ in $N$. $\square$

---

## Appendix A: Covering Map Extensivity
> **Theorem A.1.** For a covering map $\pi: \tilde{P} \to P$ of degree $k$: $I_{\tilde{P}}(\pi^* s) = k \cdot I_P(s)$.

**Proof.** $\pi$ is a local isomorphism, so each edge $e \in E_{\text{cov}}(P)$ admits exactly $k$ preimages in $\tilde{P}$. The pullback ensures all copies evaluate the identical identical coboundary in the target stalks. Summing over the $k \cdot |E_P|$ identical local evaluations yields $k \cdot \sum_e \|\delta_e(s)\|$. Thus the $\ell^1$ norm scales extensively. $\square$
