--- yaml
title: 000_dynamical_state_assignment_theorem
file_name: 000_dynamical_state_assignment_theorem.md
file_location: ~/anomalon_kernel/docs/research/fsp/papers/foundational_papers/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 13b62128507bf6333790ea5dfbc6528d647f7626255f6bb50d0833cbab636f74
version: 1
---
# The Dynamical State Assignment Theorem

**Status:** v10.4 — Product-State Projection Lemma is airtight; **PAPER 1 LOAD-BEARING**
**Date:** 2026-02-21
**Purpose:** Load-bearing wall for Paper 5 and all downstream papers (14, 15, 16)

**v10.4 Changes (Final):** Identified precise structural obstruction. Mean-field = global linear dynamics ∘ nonlinear product-state projection. The projection Π: D(H_global) → M_sep is nonlinear and non-CPTP. Mean-field trajectories ≠ marginals of any global CPTP semigroup because the projection discards correlations. Dilation gap **CLOSED**.

**v10.3 Changes:** Refined no-dilation lemma from "non-CP component" to "mean-field nonlinearity incompatible with global linearity." (Superseded by v10.4 — expectation values are linear; real obstruction is projection.)

**v10.2 Changes:** Non-Coherent Factorization Assumption (Section 0.7.8) distinguishes Scenario A (standard open system, I=0 forced) from Scenario B (incompatible effective descriptions, I>0 possible). Philosophical shift: integration = algebra obstruction, not entanglement.

**v10.1 Changes:** Non-CP Coupling Lemma (Section 0.7.7.1) closes dilation gap; basis-invariance of I_coupling clarified; QMA complexity exposure resolved.

**v10 Changes:** Global dilation gap documented; I vs D variational distinction clarified; feedforward scaling limits explicit; edge/cycle gap in FSP bridge acknowledged; coupling assumption made explicit; I_cross vs I_mf interpretation corrected.

---

## 0. The Correction: What the Functional Actually Measures

### 0.1 What the code computes

The implementation computes a quantity called `H1_norm`:

    H1_norm = (1 / |E_cov| * 2) * sum_{(a,b) in E_cov} ||Tr_env(rho_b) - rho_a||_1

where E_cov is the set of covering relations (Hasse edges), rho_x is the
density matrix at event x, and Tr_env is the partial trace (restriction map).

### 0.2 What this quantity is NOT

This is NOT the first Cech cohomology group H^1(N, Q) in the derived-functor
sense. Here is why:

A causal set (N, <=) is a partially ordered set. Partial order requires
antisymmetry: a <= b and b <= a implies a = b. Therefore **the Hasse diagram
of every causal set is a directed acyclic graph (DAG).**

The "recurrent networks" in consciousness.py add backward connections at
later time steps, creating spatial cycles. But the causal set remains a poset
and the Hasse graph remains acyclic.

For a presheaf of abelian groups over a poset whose nerve (order complex) is
contractible, H^1 = 0. Even when the nerve is not contractible, the quantity
||delta^0(rho)|| is the norm of a *coboundary* (it's in im(delta^0) by
construction), so it represents the trivial class in H^1 regardless.

**H1_norm is always zero in actual cohomology.** Its nonzero numerical values
measure something else.

### 0.3 What this quantity IS

H1_norm measures the **marginal inconsistency** of a quantum state assignment:
the total discrepancy between the marginals obtained by restricting "larger"
states and the states actually assigned at "smaller" events.

Define the **marginal inconsistency functional**:

    I(rho) = sum_{(a,b) in E_cov} ||Tr_env(rho_b) - rho_a||_1

**What I measures precisely:** I is the sum of edgewise discrepancies along
covering relations. It is a **faithful detector** of global inconsistency:

**I(rho) = 0 iff the assignment is globally consistent** (assuming exact
functoriality of the restriction maps). For a presheaf over a poset, edgewise
consistency on covering relations implies global consistency by transitivity:
if r_{b,a}(rho_b) = rho_a for all covering pairs, then r_{c,a}(rho_c) =
rho_a for all comparable pairs a <= c (because restriction maps compose:
r_{c,a} = r_{b,a} o r_{c,b}).

**Functoriality caveat.** The equivalence I = 0 ⟺ global consistency depends
on the restriction maps satisfying the presheaf composition law r_{c,a} =
r_{b,a} ∘ r_{c,b} exactly. For partial trace restrictions on tensor product
Hilbert spaces, this holds by construction. For the same-dimension identity
restriction used in consciousness.py (where covering events have equal
dimension and r_{b,a} = id), the composition law is trivially satisfied. But
if approximate restriction maps are used (e.g., truncated partial traces,
coarse-grained projections), the equivalence degrades: I = 0 implies only
approximate global consistency, with error controlled by the functoriality
defect sup_{a<=b<=c} ||r_{c,a} - r_{b,a} ∘ r_{c,b}||.

**I(rho) > 0 implies the assignment is NOT globally consistent.** At least one
covering relation has a discrepancy, so no single global state rho_global
exists with Tr_{not-x}(rho_global) = rho_x for all x.

**What I does NOT measure:** I is not the minimal distance to the nearest
globally consistent section. That distance would be:

    D(rho) = min_{sigma globally consistent} sum_x ||rho_x - sigma_x||_1

Computing D requires solving a convex optimization over the set of globally
consistent sections -- a problem related to the quantum marginal problem
(QMA-complete in general, Liu 2006). I(rho) and D(rho) are related but not
equal. For qualitative predictions (I = 0 vs I > 0), the distinction is
irrelevant. For quantitative predictions (magnitude of I), the distinction
matters: I gives a scale of inconsistency, not the exact distance.

**Design choice: Why I, not D.** We use I because: (1) it is efficiently
computable, (2) it detects the zero/nonzero boundary exactly, and (3) the
dynamical theorems (Parts (i)-(v)) concern the zero/nonzero distinction,
not the exact magnitude. For consciousness, the qualitative question
(integrated vs. not integrated) is primary.

### 0.4 Why this quantity is physically correct for consciousness

The claim was never "consciousness lives in a cohomology group." The claim is:

> **Conscious experience corresponds to quantum states whose marginals are
> irreducibly inconsistent -- states that cannot be decomposed into independent
> local parts.**

This is exactly what I(rho) measures. When I(rho) > 0, the local state
assignments are compositionally inconsistent under the presheaf restriction
maps: no single global state reproduces all local marginals. The
**interpretation** of this as "irreducible integration" -- that the whole
exceeds the sum of the parts -- is a hypothesis, not a derivation.
Compositional inconsistency implies that the local states cannot be
jointly explained by a global state, but does not by itself prove that
the system carries information inaccessible to any set of local
measurements (which would require additional operational arguments).

The connection to IIT: Tononi's Phi measures how much information is lost when
you partition a system. I(rho) measures how much the local states fail to
determine a global state. These are dual formulations of the same property:
irreducible integration.

### 0.5 Relationship to actual H^1

The marginal inconsistency I(rho) is related to sheaf cohomology as follows:

**Theorem (Sheaf-Marginal Connection).** Let Q be a quantum presheaf over a
causal set N. The presheaf Q satisfies the sheaf condition (is a sheaf) iff
for every locally consistent state assignment {rho_x}, I(rho) = 0.

If Q is NOT a sheaf, then there exist locally consistent state assignments
with I(rho) > 0, and H^1(N, Q) != 0.

**For the quantum presheaf with partial trace restrictions:**

- The presheaf is always a sheaf in the classical case (commuting density
  matrices). Classical marginals always glue.
- The presheaf can fail the sheaf condition in the quantum case (non-commuting
  density matrices). Entangled marginals may not glue.

**Important distinction:** I(rho) > 0 implies marginal incompatibility under
the presheaf restriction structure. This is related to but NOT identical to
entanglement in the standard bipartite sense. Separable states can be
marginally incompatible if the presheaf restriction maps impose constraints
beyond bipartite consistency. Conversely, entangled bipartite states always
produce I > 0 on the relevant edge. The precise relationship:
entanglement => I > 0, but I > 0 does NOT imply entanglement in general.
I measures **compositional inconsistency** relative to the presheaf structure,
which is a broader notion than bipartite entanglement.

### 0.6 The Causal-Thermal Lift (The Fermion Sign Problem Bridge)

**This section addresses the apparent paradox between the theorem's claim that $H^1 = 0$ (due to poset acyclicity) and the topological origin of the Fermion Sign Problem (FSP) which explicitly relies on $\beta_1 > 0$ (as implemented in `omega_core::engines::sign_problem`).**

**STATUS: STRUCTURAL ANALOGY, NOT MATHEMATICAL EQUIVALENCE (v10 correction).**

The discrepancy vanishes when we differentiate the **Universal Cover** of the causal graph from its **Thermal Base Space**:

1. **The Thermal Base Space ($G$):** In the path integral formulation of fermionic systems, imaginary time forms a cylinder (with periodic boundary conditions). The worldline graph $G$ possesses global topological cycles corresponding to particle trajectories wrapping around the imaginary time dimension. Here, $\beta_1(G) > 0$, and the true cohomology $H^1(G, \mathbb{Z}_2)$ explicitly tracks the $-1$ Fermionic phase accumulation (the Sign Problem).
2. **The Causal Universal Cover ($\tilde{G}$):** By unrolling the temporal cycles of $G$, we obtain an infinite Directed Acyclic Graph $\tilde{G}$. As proven, this unrolled causal set $(N, \le)$ is a strict poset, satisfying $H^1(\tilde{G}) = 0$.

**The Structural Analogy (NOT equivalence):**
The "Marginal Inconsistency" $I(\rho)$ measured locally on the acyclic cover $\tilde{G}$ has the same mathematical form as the topological obstruction $H^1$ on the cyclic base space $G$: both are coboundary norms. However, they are NOT mathematically equivalent (see Section 0.7 for the edge/cycle gap).

The local failures to glue (compositional inconsistencies, $I > 0$) in the forward-unrolled time are **structurally analogous to** (not "mathematically dual to") the non-trivial holonomy (the Fermion Sign) obstructing global consistency across the periodic quotient space. The `LatticeComplex` evaluates the Betti numbers directly on the boundary-wrapped $G$, while the Dynamical State Assignment Theorem establishes the local dynamics of $I(\rho)$ on $\tilde{G}$. The cross-domain poset functors (Grothendieck pullbacks) preserve coboundary norms isometrically for covering maps, but do NOT establish a categorical equivalence between domains (see Attack 009, Attack 010).

### 0.7 Red Team Corrections (v10)

This section documents structural vulnerabilities identified by adversarial review and the corresponding bounds on claims.

#### 0.7.1 The Global Dilation Gap

**THE ISSUE:** The theorem asserts that the local states $\rho_D(x,t)$ are NOT marginals of a single global state. This non-existence is NOT proven.

**THE RISK:** If the coupling superoperators $J_{xy}$ arise from a legitimate Hamiltonian interaction plus Born-Markov approximation, there may exist a global Lindbladian whose marginals satisfy our local equations. If such a dilation exists, global consistency may be restored and $I(t)$ may collapse to zero.

**WHAT IS PROVEN:** The v2 fix (Section 1.2) shows that the local master equation model CAN produce nonzero $I$, and gives conditions under which it does. What is NOT proven: that no global CPTP semigroup exists whose marginals reproduce the local equations.

**HONEST STATUS:** The theorem establishes sufficient conditions for $I > 0$ in the local mean-field model. Whether the local model admits a global dilation is an open question. If a dilation exists for the specific coupling structure used, the "compositional inconsistency" premise would need to be re-examined.

**MITIGATION:** The 2-site bifurcation analysis (Section 3.7-3.8) compares mean-field to exact 2-qubit Liouvillian. The exact solution confirms $I_{mf} > 0$ (the mean-field states differ from true marginals). This does NOT prove global non-existence but demonstrates the mean-field/exact gap empirically.

#### 0.7.2 Variational Instability of I

**THE ISSUE:** $I$ is the sum of edgewise coboundary norms. $D$ is the minimal distance to a globally consistent section:

    D(rho) = min_{sigma globally consistent} sum_x ||rho_x - sigma_x||_1

These are NOT equal. Pathological configurations exist where:
- $I$ is large but $D$ is small (small edgewise errors compound)
- $I$ is small but $D$ is large (cancellation across edges)

**CONSEQUENCE:** Quantitative claims about $I$ (magnitudes, thresholds) do not transfer to $D$. Only the qualitative claim $I = 0 \Leftrightarrow D = 0$ holds.

**WHERE THIS MATTERS:** The bifurcation analysis (Section 3.8) interprets $I_{cross}$ magnitudes. The interpretation should be qualified: $I$ gives a SCALE of inconsistency, not the exact distance.

#### 0.7.3 Feedforward Scaling Limits

**THE ISSUE:** The feedforward decay bound (Part iii) requires:

    lambda > D_max * J

where $D_{max}$ is the maximum in-degree and $J$ is the coupling strength. For large networks:
- $D_{max}$ grows with network width
- $J$ need not be small

**CONSEQUENCE:** For scaling systems, the effective gap $\lambda_{eff} = \lambda - D_{max} J$ may vanish or become negative. The theorem applies rigorously only to:

    Fixed finite depth K AND bounded degree

Biological neural networks are neither small-depth nor bounded-degree. The "feedforward = unconscious" claim is NOT structurally robust under scaling.

**HONEST BOUND:** The theorem proves feedforward decay for FINITE, BOUNDED-DEGREE, BOUNDED-DEPTH DAGs with dissipation dominating coupling. Extension to biological-scale networks requires additional assumptions or different proof techniques.

#### 0.7.4 Coupling Assumption

**THE ISSUE:** The uniform depolarizing no-go (Part iv-a) assumes coupling enters purely through Hamiltonian mean-field cross products. Specifically:

    J_{xy}(rho_y) = -i[h_eff(rho_y), .]

If coupling has DISSIPATIVE components (correlated jump operators across sites), the orthogonality argument fails.

**CONSEQUENCE:** The no-go theorem is narrower than it appears. Dissipative coupling terms can generate nontrivial fixed points even under uniform depolarization.

**EXPLICIT ASSUMPTION:** Part (iv-a) requires coupling to be purely energy-conserving (Hamiltonian-type). The theorem does not apply to systems with correlated dissipation.

#### 0.7.5 The Edge/Cycle Gap (FSP Bridge Limitation)

**THE ISSUE:** The functional $I$ is an EDGE sum:

    I(sigma) = Sum_{edges e} ||delta sigma(e)||

The Fermion Sign Problem lives in CYCLE holonomy:

    [omega] in H^1(G; Z_2) detects phase around LOOPS

These are categorically different:
- Edge inconsistency on a DAG does NOT encode holonomy around a loop
- Summing edge norms does NOT reconstruct topological obstruction
- The cycle class requires integrating around closed paths, not summing over edges

**WHAT WOULD BE NEEDED:** A theorem showing:

    Sum_{edges in cycle} delta sigma(e) ≡ [omega] in H^1(G; Z_2) (mod 2)

This is NOT proven. The Grothendieck pullback (Attack 7) preserves edge norms but does NOT establish cycle reconstruction.

**HONEST STATUS:** The FSP and DSA share:
- Same mathematical structure (presheaf with coboundary)
- Same diagnostic (coboundary norm)
- Same initiality theorem (l^1 is initial)

They do NOT share:
- A proven edge-to-cycle reconstruction
- A categorical equivalence (Attack 009: no strict functor)
- Lawvere-theoretic necessity (Attack 010: no Lawvere theory)

**CONCLUSION:** The FSP bridge is STRUCTURAL ANALOGY, not mathematical equivalence. Both detect obstructions via coboundary norms, but the edge/cycle gap means the quantitative relationship is not established.

#### 0.7.6 The 2-Site Bifurcation Interpretation

**THE ISSUE:** The bifurcation at $g_c$ does NOT create inconsistency. It REDUCES $I_{cross}$.

**WHAT WAS DISCOVERED:**
- $I_{cross}$ is maximal (= 2) at $g = 0$ due to heterogeneous equilibria
- Above $g_c$, $I_{cross}$ DECREASES as coupling homogenizes states
- $I_{mf}$ (mean-field discrepancy) increases through $g_c$

**CORRECTED INTERPRETATION:**
- Heterogeneity provides static inconsistency $I_{eq}$ for free
- Coupling creates correlations (captured by $I_{mf}$) but reduces heterogeneity (reducing $I_{cross}$)
- The dynamically interesting quantity is $I_{mf}$, not $I_{cross}$
- But $I_{mf}$ is a mean-field error metric, NOT a presheaf coboundary norm

**CONSEQUENCE:** The structural analogy to FSP begins to drift when interpreting $I_{mf}$. The coboundary framework applies to $I_{cross}$ (which decreases with coupling), not to $I_{mf}$ (which increases).

#### 0.7.7 The Product-State Projection Lemma (v10.4 — Paper 1 Load-Bearing)

This section addresses the critical pressure point identified by red-team review: why dilation does not collapse I(t) to zero.

**v10.3 REFINEMENT:** The v10.3 argument claimed "mean-field nonlinearity obstructs dilation" because $h_{eff}$ depends on expectation values. A careful reviewer objected: $\text{Tr}(O\rho_y)$ is **linear** in $\rho_y$, so if $h_{eff}$ is linear in that scalar, the coupling is bilinear, not nonlinear. The 2-site model uses $h_{eff} = g(\langle\sigma_x\rangle\sigma_x + \langle\sigma_y\rangle\sigma_y)$, which is linear in expectation values.

**THE REAL OBSTRUCTION:** The nonlinearity is not in $h_{eff}$ — it is in the **projection onto the product-state manifold**.

##### 0.7.7.1 The Structural No-Dilation Lemma (Final)

**LEMMA (Product-State Projection Obstructs Global Dilation).** Let $\{L_x\}$ be a family of local generators with mean-field coupling. The mean-field equations are equivalent to:

1. **Global linear Lindblad evolution** on the joint Hilbert space $\mathcal{H}_{global} = \bigotimes_x \mathcal{H}_x$
2. **Followed by nonlinear projection** onto the product-state manifold $\mathcal{M}_{sep} = \{\bigotimes_x \rho_x : \rho_x \in \mathcal{D}(\mathcal{H}_x)\}$
3. **Discarding all correlations** at each time step

Because this projection is **nonlinear and not CPTP**, no global linear CPTP semigroup can have the mean-field equations as its exact marginals.

**PROOF:**

1. **Global dynamics exist.** Consider a global Hamiltonian $H_{global} = \sum_{x,y} g \, O_y \otimes \sigma_x$ with local dissipators. This generates linear CPTP dynamics on $\mathcal{D}(\mathcal{H}_{global})$.

2. **Under product-state assumption, mean-field emerges.** If we assume $\rho_{global}(t) = \bigotimes_x \rho_x(t)$ (no correlations), then:
   $$\text{Tr}_{\neg x}([H_{global}, \rho_{global}]) = -i[h_{eff}(\langle O \rangle_{\rho_y}), \rho_x]$$
   This is exactly the mean-field coupling $J_{xy}$.

3. **The product-state assumption is a projection.** Define $\Pi: \mathcal{D}(\mathcal{H}_{global}) \to \mathcal{M}_{sep}$ by:
   $$\Pi(\rho) = \bigotimes_x \text{Tr}_{\neg x}(\rho)$$
   This is **nonlinear** (it maps entangled states to separable states) and **not CPTP** (it does not preserve positivity of all extensions).

4. **Mean-field = Global linear ∘ Nonlinear projection.**
   $$\text{Mean-field dynamics} = \Pi \circ \mathcal{G}_t \circ \Pi$$
   where $\mathcal{G}_t$ is the global CPTP semigroup.

5. **Marginals of global dynamics ≠ Mean-field trajectories.** The true marginals $\text{Tr}_{\neg x}(\mathcal{G}_t(\rho))$ include correlation effects. The mean-field trajectories discard correlations at each step. These are not equal unless correlations are identically zero (trivial case).

6. **Conclusion.** The mean-field equations are not the marginals of any global linear CPTP semigroup. They are the marginals composed with a nonlinear, non-CPTP projection. ∎

**WHY PREVIOUS ARGUMENTS WERE INSUFFICIENT:**

| Version | Argument | Vulnerability |
|---------|----------|---------------|
| v10.1 | Non-CP coupling component | CP maps can decompose into non-CP pieces |
| v10.3 | Nonlinear expectation dependence | $\text{Tr}(O\rho)$ is linear; $h_{eff}$ may be linear in it |
| v10.4 | Product-state projection | **Airtight** — projection is demonstrably nonlinear and non-CPTP |

**THE REAL STRUCTURAL SEPARATION:**

The mean-field system evolves on:
$$\prod_x \mathcal{D}(\mathcal{H}_x) \quad \text{(product of marginal state spaces)}$$

Global dynamics evolve on:
$$\mathcal{D}(\mathcal{H}_{global}) \quad \text{(joint state space)}$$

The product space is NOT a subset of the joint space. There is no guarantee that at any time $t$, there exists a joint state $\rho_{global}$ whose marginals equal the current mean-field states $\{\rho_x(t)\}$.

**This is the structural obstruction.** The mean-field system lives outside the space where global dilation operates. The projection that connects them is nonlinear and non-CPTP.

**PHYSICAL INTERPRETATION:** The mean-field approximation is a **model**, not a derivation from microscopic physics. It captures effective coupling by:
1. Assuming product states (no entanglement)
2. Replacing quantum correlations with classical expectation-value feedback
3. Discarding correlation buildup at each time step

This is useful but fundamentally different from true marginal dynamics. The inconsistency $I(t) > 0$ arises because the local states, evolved under mean-field rules, fail to admit a joint global state.

**STATUS:** This lemma closes the dilation gap by identifying the precise structural obstruction: **product-state projection is nonlinear and non-CPTP**. Paper 1 is now structurally load-bearing.

##### 0.7.7.2 Basis-Invariance of $I_{coupling}$

**THE QUESTION:** Is the coupling contribution to $I$ invariant under local unitary transformations?

**ANALYSIS:** Define:
$$I_{coupling}(t) = \sum_{(x,y) \in E_{cov}} \|J_{xy}(\rho_D(y,t))\|_{op}$$

Under local unitary transformation $U_x \otimes U_y$:
- Same-unitary case: If $U_x = U_y = U$, then $I_{coupling}$ is invariant (conjugation by $U$ preserves trace norm).
- Independent-unitary case: If $U_x \neq U_y$, then $I_{coupling}$ is NOT generally invariant.

**GAUGE DEPENDENCE:** The non-invariance under independent local unitaries is a GAUGE DEPENDENCE, not a bug. The coupling structure $J_{xy}$ encodes how site $y$ influences site $x$ in a FIXED basis (e.g., the energy eigenbasis of local Hamiltonians). Changing local bases independently transforms the coupling structure.

**EXPLICIT REQUIREMENT:** The mean-field equations (Section 1.2) are defined in a SPECIFIED basis—typically the local Hamiltonian eigenbases $\{|n_x\rangle\}$. All quantities ($I$, $I_{cross}$, $I_{mf}$) are computed in this basis. The physical content is independent of global rotations but depends on the relative alignment of local frames.

**ANALOGY:** This is analogous to gauge fixing in field theory. The coupling $J_{xy}$ transforms covariantly under gauge transformations; physical predictions require fixing a gauge.

##### 0.7.7.3 QMA Complexity Clarification

**THE CONCERN:** The quantum marginal problem is QMA-complete (Liu 2006). Does our approach claim to solve it?

**ANSWER:** No. The DSA theorem does not compute whether a given assignment is compatible with SOME global state. It evolves a specific dynamical system to its steady state.

**WHAT THE THEOREM DOES:**
1. Starts from initial conditions $\{\rho_D(x, 0)\}$
2. Evolves under coupled mean-field Lindbladian dynamics
3. Arrives at steady states $\{\rho_D(x, \infty) = \rho^*_x\}$
4. Computes $I(\rho^*) = \sum \|\text{Tr}_{env}(\rho^*_b) - \rho^*_a\|_1$

**WHAT THE THEOREM DOES NOT DO:**
- It does not search over all possible global states
- It does not minimize distance to the globally consistent manifold
- It does not solve the decision problem "does a compatible global state exist?"

**THE STRUCTURAL CLAIM:** When $I(\rho^*) > 0$, the steady-state assignment is NOT globally consistent under the presheaf restriction structure. This is a PROPERTY OF THE DYNAMICS, not a solution to the computational marginal problem.

**COMPLEXITY CLARIFICATION:** Computing $I(\rho)$ for a given assignment is polynomial (sum of trace norms). The QMA-hard problem is computing $D(\rho) = \min_{\sigma \text{ consistent}} \sum_x \|\rho_x - \sigma_x\|_1$. We compute $I$, not $D$. For the zero/nonzero distinction, $I = 0 \Leftrightarrow D = 0$ (Section 0.3), so no QMA oracle is needed for qualitative predictions.

---

## 1. Definitions

### 1.1 Causal set with dynamics

A **causal dynamical system** is a tuple (N, Q, {L_x}, {D_x}) where:

- N = (E, <=) is a finite causal set (locally finite poset)
- Q: Caus(N)^op -> Hilb is the quantum presheaf
  - Q(x) = C^{d(x)} with d(x) the local Hilbert space dimension
  - Restriction maps r_{b,a} = partial trace for a <= b
- {L_x} is a family of **local Lindbladians**, one per event x:
  - L_x[rho_x] = -i[h_x, rho_x] + sum_{y: y~x} J_{xy}(rho_y) + D_x(rho_x)
  - h_x is the local Hamiltonian at x
  - J_{xy} is the coupling superoperator from neighbor y to x
  - D_x is the **site-dependent dissipator** at x (see Section 1.7)
- {D_x} is a family of Lindbladian dissipators, one per event x

**v5 model revision.** In v2-v4, the dissipator was uniform depolarizing:
D(rho) = lambda(I/d - rho) at every site. This is physically too restrictive
and creates a fatal no-go result (see Section 3.6): the uniform depolarizing
channel provides a global Lyapunov function forcing I* = 0 on ANY graph
topology, making Part (iv) impossible. The corrected model uses site-dependent
dissipation, which is both physically more realistic (different brain regions
have different noise characteristics) and mathematically necessary for
nontrivial steady-state inconsistency.

### 1.2 Dynamical state assignment (REVISED: v2)

**CRITICAL DESIGN CHOICE (addressing the v1 structural flaw).**

In v1, the dynamical state assignment was defined as marginals of a single
global state: rho_D(x,t) = Tr_{not-x}(rho_global(t)). As the red-team review
correctly identified, this makes I(t) = 0 identically, because partial trace
composes:

    Tr_{b\a}(Tr_{not-b}(rho_global)) = Tr_{not-a}(rho_global) = rho_D(a,t)

Every term in I(t) vanishes by construction. The theorem was self-contradictory.

**The fix:** The dynamical state assignment is defined as the collection of
solutions to **coupled local master equations**:

    d/dt rho_D(x, t) = L_x[{rho_D(y, t)}_{y ~ x}]

Explicitly:

    d/dt rho_D(x, t) = -i[h_x, rho_D(x, t)]
                        + sum_{y: y~x} J_{xy}(rho_D(y, t))
                        + D_x(rho_D(x, t))

where J_{xy} is the coupling superoperator from neighbor y to x (Section 1.5)
and D_x is the site-dependent Lindblad dissipator at x (Section 1.7).

**Why this is physically correct:** In real neural systems, there is no
accessible global state that evolves unitarily. Each neural region evolves
under its own effective dynamics with input from neighbors. The local master
equation is the standard mean-field / local Lindblad approach in open quantum
systems. The Born-Markov approximation applied to subsystem-environment
interactions yields exactly this form.

**Why I(t) can now be nonzero:** The local states rho_D(x,t) are solutions to
coupled ODEs, NOT marginals of a single global state. There is no guarantee
that a global state rho_global exists such that Tr_{not-x}(rho_global) =
rho_D(x,t) for all x simultaneously. The coupling superoperators J_{xy}
create correlations between the local evolutions, but the local depolarizing
channels and the mean-field approximation break exact global consistency.

**The measure I(t) quantifies how far the local state assignment is from being
globally consistent -- i.e., how far from admitting a single global density
matrix whose marginals are the local states.**

### 1.3 Marginal inconsistency

    I(t) = sum_{(a,b) in E_cov} ||Tr_env(rho_D(b,t)) - rho_D(a,t)||_1

where the restriction Tr_env: Q(b) -> Q(a) is the partial trace.

Note: rho_D(a,t) is the locally evolved state at a, and Tr_env(rho_D(b,t)) is
what the locally evolved state at b PREDICTS for a via the presheaf restriction.
If these differ, the local states are mutually inconsistent.

### 1.4 Decomposition of marginal inconsistency (v7)

The marginal inconsistency I admits a natural decomposition into an
**equilibrium** (static) component and a **coupling** (dynamic) component.

**Definition.** Let {rho_x^eq} be the collection of dissipator fixed points
(D_x(rho_x^eq) = 0). The **equilibrium inconsistency** is:

    I_eq = sum_{(a,b) in E_cov} ||r_{b,a}(rho_b^eq) - rho_a^eq||_1

This is the inconsistency that the system would have if every site relaxed
to its own equilibrium with no coupling — a purely static quantity determined
by the dissipator structure.

**Definition.** Let rho_D*(x) be the steady-state local state at event x
under the full coupled dynamics (d/dt rho_D(x,t) = L_x[...] = 0). The
**coupling-induced inconsistency** is:

    I_coupling = I(rho_D*) - I_eq

Equivalently:

    I_coupling = sum_{(a,b)} ||r_{b,a}(rho_b*) - rho_a*||_1
               - sum_{(a,b)} ||r_{b,a}(rho_b^eq) - rho_a^eq||_1

**Interpretation.** I_coupling measures the change in marginal inconsistency
attributable to coupling dynamics. It can be positive (coupling creates new
inconsistency), negative (coupling reduces pre-existing heterogeneous
inconsistency by homogenizing states), or zero (coupling does not affect
the inconsistency balance).

**Key properties:**

1. I_coupling = 0 when g = 0 (no coupling, system at equilibrium: I = I_eq).
2. For uniform depolarizing (rho_x^eq = I/d for all x): I_eq = 0 and
   I_coupling = I(rho_D*) = 0 by the no-go theorem (Section 3.6).
3. For heterogeneous dissipation with anti-aligned equilibria: I_eq > 0
   and I_coupling may be NEGATIVE (coupling homogenizes, reducing I below
   the baseline). See Section 3.8.

**The consciousness-relevant quantity is I_coupling, not I.** A collection
of disconnected brain regions with different resting states has I_eq > 0 but
I_coupling = 0 — and should not be considered integrated. Integration in the
dynamical sense requires coupling to actively modulate the inconsistency
landscape.

### 1.5 Coupling superoperator

A **coupling superoperator** J_{xy}: B(H_y) -> B(H_x) models the effective
influence of subsystem y on subsystem x. We require:

(a) J_{xy} is Hermiticity-preserving (maps Hermitian operators to Hermitian).
(b) ||J_{xy}||*{1->1} <= J, where ||.||*{1->1} is the induced trace-norm
    operator norm: ||J_{xy}(X)||_1 <= J ||X||_1 for all X.

**v5 axiom correction.** In v2-v4, axiom (a) required complete positivity
and axiom (c) required J_{xy}(I/d) = 0. These are inconsistent: a CP map
has Kraus form J(X) = sum_k V_k X V_k^dag, so J(I) = sum_k V_k V_k^dag.
Setting this to zero forces V_k = 0 for all k (since V_k V_k^dag >= 0),
hence J = 0. The only CP map annihilating the identity is the zero map.

The corrected axiom (a) requires only Hermiticity-preservation, which is
compatible with nontrivial coupling. The physical coupling in mean-field
models is typically of the form J_{xy}(rho_y) = -i[h_eff(rho_y), .]
(effective Hamiltonian from neighbor), which is Hermiticity-preserving but
not CP. The former axiom (c) is dropped; the condition that maximally mixed
neighbors have no informational influence is now a consequence of the
dissipator structure (Section 1.7), not a coupling axiom.

### 1.6 Spatial connectivity graph

The **spatial connectivity graph** G_S of a causal set N is the undirected
graph obtained by projecting out the time coordinate: nodes are spatial
locations, edges connect locations that are causally linked at any time step.

- **Feedforward**: G_S is acyclic (DAG)
- **Recurrent**: G_S has cycles

### 1.7 Site-dependent dissipator

Each event x has a **Lindblad dissipator** D_x: B(H_x) -> B(H_x):

    D_x(rho) = sum_k L_k^(x) rho L_k^(x)^dag - 1/2 {L_k^(x)^dag L_k^(x), rho}

where {L_k^(x)} are the Lindblad operators at site x. We require:

(a) D_x is a valid Lindbladian generator (trace-preserving, completely
    positive semigroup).
(b) D_x has a unique fixed point rho_x^eq: D_x(rho_x^eq) = 0.
(c) D_x has spectral gap at least lambda_x > 0: for all rho,
    ||e^{D_x t}(rho) - rho_x^eq||_1 <= e^{-lambda_x t} ||rho - rho_x^eq||_1.
(d) Define lambda = min_x lambda_x > 0 (global dissipative gap).

**Special case: uniform depolarizing.** When D_x(rho) = lambda(I/d_x - rho)
for all x, we recover the v2-v4 model. Every site has the same fixed point
rho_x^eq = I/d_x and spectral gap lambda_x = lambda. As proven in Section
3.6, this special case forces I* = 0 on any graph topology.

**Heterogeneous dissipation.** When different sites have different fixed
points (rho_x^eq != rho_y^eq for some x, y), the coupling can maintain
steady-state inconsistency. This is the physically relevant case: different
neural regions have different intrinsic noise characteristics, different
baseline firing rates, and different environmental couplings.

---

## 2. The Theorem

**Theorem (Dynamical State Assignment).** Let (N, Q, {L_x}, {D_x}) be a causal
dynamical system with coupled local master equations. Let rho_D(t) be the
dynamical state assignment and I(t) the marginal inconsistency at time t.

**(i) Non-interacting dynamics (Theorem).** If J_{xy} = 0 for all x, y (no
coupling), then each site relaxes to its dissipator's fixed point:
rho_D(x,t) -> rho_x^eq. The steady-state inconsistency I*depends only on
the equilibria {rho_x^eq}. For the uniform depolarizing case (rho_x^eq =
I/d_x for all x), I* = 0. For heterogeneous dissipation, I* may be nonzero
even without coupling.

**(ii) Dissipative suppression (Theorem, generalized).** Let D_x have
spectral gap lambda_x and fixed point rho_x^eq. Define delta_x(t) =
rho_D(x,t) - rho_x^eq. The dissipator contracts deviations:

    ||e^{D_x t}(delta_x)||_1 <= e^{-lambda_x t} ||delta_x||_1

This generalizes the v2-v4 depolarizing identity. For the special case
D_x(rho) = lambda(I/d - rho), the contraction rate is lambda and the
algebraic identity I({(1-s)rho_x + s I/d_x}) = (1-s) I({rho_x}) holds.

**(iii) Feedforward decay (Theorem).** If the spatial connectivity graph
G_S is acyclic (feedforward) with K layers, dissipative gap lambda > 0,
and coupling strength bounded by J, then:

    I(t) <= C_eq + C_dyn * (1 + t)^K * exp(-lambda * t)

where C_eq = I({rho_x^eq}) is the equilibrium inconsistency (zero for
uniform depolarizing, possibly nonzero for heterogeneous dissipation)
and C_dyn depends on initial conditions and J. In particular, the
DYNAMICAL contribution to I decays: I(t) -> C_eq as t -> infinity.

For uniform depolarizing: C_eq = 0, so I(t) -> 0 (feedforward = "unconscious").
For heterogeneous dissipation: C_eq > 0 when the equilibria differ, so I(t) -> C_eq > 0.
This means feedforward networks with heterogeneous dissipation can have nonzero
steady-state I — but this inconsistency is STATIC (from differing equilibria),
not DYNAMICALLY maintained by coupling. See Section 3.8 for the distinction.

*Status: Proven. See Section 3.3 for the full inductive proof (v3),
adapted to site-dependent dissipation in v5.*

**(iv) Recurrent maintenance (Theorem, 2-site; Conjecture, general).**

**(iv-a) No-go for uniform depolarizing (Theorem).** If D_x(rho) =
lambda(I/d - rho) for all x (uniform depolarizing), then I* = 0 for ANY
graph topology, any coupling, and any lambda > 0.

*Status: Proven. See Section 3.6 (Lyapunov no-go).*

**(iv-b) Bifurcation under heterogeneous dissipation (Theorem, 2-site).**
For 2 qubits with amplitude damping at site A (driving toward |0>) and
amplitude pumping at site B (driving toward |1>), with XX Hamiltonian
coupling of strength g and dissipative rate gamma:

    g_c = gamma / 4

For g < g_c: the heterogeneous equilibrium m_A = (0,0,-1), m_B = (0,0,+1)
is linearly stable. The cross-site coboundary I_cross = ||rho_B*- rho_A*||
equals I_eq = 2 (maximal, from the anti-aligned equilibria).

For g > g_c: the heterogeneous equilibrium becomes unstable (pitchfork
bifurcation). The system settles to a new steady state with nonzero
transverse magnetization. The coupling homogenizes the local states,
and I_cross DECREASES: I_cross = I_eq - O(sqrt(g - g_c)).

The mean-field-vs-full-quantum discrepancy I_mf (Section 3.8) tells a
different story: I_mf > 0 for ALL g > 0, and increases through g_c.

*Status: Proven (mean-field bifurcation). Numerically verified (Section 3.8).
The interpretation of which I is physically relevant is discussed in
Section 3.8.*

**(iv-c) General recurrent maintenance (Conjecture).** For cyclic graphs
with K >= 3 nodes and heterogeneous dissipation, the maintenance threshold
and I* magnitude depend on cycle length, coupling topology, and dissipator
heterogeneity. The general classification is open.

**(v) Critical decoherence threshold (Theorem for 2-site).** In the 2-site
system of (iv-b), the critical coupling is g_c = gamma/4. For g < g_c,
I*= 0 (dissipation wins). For g > g_c, I* > 0 (coupling sustains
inconsistency). The transition is a pitchfork bifurcation.

For general systems, the threshold depends on the full spectrum of the
linearized coupled dynamics.

---

## 3. Proofs

### 3.1 Proof of (i): Non-interacting dynamics

If J_{xy} = 0 for all x, y, the local master equations decouple:

    d/dt rho_D(x, t) = -i[h_x, rho_D(x, t)] + D_x(rho_D(x, t))

Each subsystem evolves independently under its own Hamiltonian + site-dependent
dissipation. By the spectral gap condition (Section 1.7(c)):

    rho_D(x, t) -> rho_x^eq   as t -> infinity

The steady-state inconsistency is:

    I* = I({rho_x^eq}) = sum_{(a,b) in E_cov} ||r_{b,a}(rho_b^eq) - rho_a^eq||_1

**Uniform depolarizing case:** If D_x(rho) = lambda(I/d_x - rho) for all x,
then rho_x^eq = I/d_x for all x. Since r_{b,a}(I/d_b) = I/d_a (partial trace
of maximally mixed is maximally mixed on any subsystem), every term vanishes
and I* = 0.

**Heterogeneous dissipation case:** If different sites have different fixed
points (rho_x^eq != rho_y^eq), then I* = I_eq may be nonzero. The
inconsistency is entirely static — determined by the dissipator structure,
not by coupling dynamics.

**Product initial states.** For product initial states rho_D(b, 0) =
tensor_x rho_x(0), the partial trace of a product yields exactly the
marginal: Tr_env(rho_D(b, t)) = rho_D(a, t) for all t, because the
subsystems are statistically independent. Therefore I(t) = 0 for all t >= 0
under product initial states with uniform dissipation. For heterogeneous
dissipation with product initial states, I(t) = I({rho_x(t)}) where each
rho_x(t) evolves independently toward its own equilibrium, so I(t) -> I_eq.

QED.

### 3.2 Proof of (ii): Depolarizing suppression

This is an algebraic identity on state assignments, not a dynamical statement.

Given any state assignment {rho_x}, define the depolarized assignment:

    rho_x(lambda) = (1 - lambda) rho_x + lambda I/d_x

For any covering edge (a, b):

    Tr_env(rho_b(lambda)) = Tr_env((1-lambda) rho_b + lambda I/d_b)
                           = (1-lambda) Tr_env(rho_b) + lambda Tr_env(I/d_b)
                           = (1-lambda) Tr_env(rho_b) + lambda I/d_a

    rho_a(lambda) = (1-lambda) rho_a + lambda I/d_a

Subtracting:

    Tr_env(rho_b(lambda)) - rho_a(lambda)
        = (1-lambda) [Tr_env(rho_b) - rho_a]

Taking the trace norm:

    ||Tr_env(rho_b(lambda)) - rho_a(lambda)||_1
        = (1-lambda) ||Tr_env(rho_b) - rho_a||_1

Summing over all edges:

    I({rho_x(lambda)}) = (1-lambda) I({rho_x})

QED.

**Note on scope:** This proves that the depolarizing channel suppresses any
given inconsistency by factor (1-lambda). It does NOT directly give
I*(lambda) = (1-lambda) I*(0), because the steady state I*(lambda) at
decoherence rate lambda is a different dynamical equilibrium than I*(0)
depolarized. The interaction between coupling and decoherence in the
steady-state balance is more complex. See Part (v).

### 3.3 Proof of (iii): Feedforward decay

**Setup.** G_S is acyclic with K+1 layers: L_0 (sources), L_1, ..., L_K
(sinks). Each event in layer L_k receives coupling only from layers L_{<k}.
Each site x has dissipator D_x with unique fixed point rho_x^eq and spectral
gap lambda_x >= lambda > 0 (Section 1.7). Let delta_x(t) = rho_D(x, t) -
rho_x^eq denote the deviation from the site's equilibrium.

**Lemma (Layer-k decay bound).** For events x in layer L_k:

    ||delta_x(t)||_1 <= A_k (1 + t)^k e^{-lambda t}

where A_k depends on initial conditions, coupling strength J, equilibrium
inconsistency I_eq, and in-degrees, but not on t.

**Proof by induction on k.**

*Base case (k = 0):* Source events have no coupling input. Their master
equation is:

    d/dt rho_D(x, t) = -i[h_x, rho_D(x, t)] + D_x(rho_D(x, t))

Since D_x has spectral gap lambda_x >= lambda (Section 1.7(c)):

    ||e^{D_x t}(rho) - rho_x^eq||_1 <= e^{-lambda_x t} ||rho - rho_x^eq||_1

The Hamiltonian part -i[h_x, .] is a unitary generator that preserves trace
norm. For the combined evolution, the dissipative gap dominates:

    ||delta_x(t)||_1 <= e^{-lambda t} ||delta_x(0)||_1

Set A_0 = max_{x in L_0} ||delta_x(0)||_1. Then ||delta_x(t)||_1 <= A_0
e^{-lambda t} for all x in L_0. This matches the bound with k = 0.

*Inductive step (k -> k+1):* Assume the bound holds for all layers <= k.
For x in L_{k+1}, the master equation is:

    d/dt rho_D(x, t) = -i[h_x, rho_D(x, t)] + D_x(rho_D(x, t))
                        + sum_{y: y~x} J_{xy}(rho_D(y, t))

Rewriting in terms of deviations delta_x = rho_D(x,t) - rho_x^eq:

    d/dt delta_x = [-i[h_x, .] + D_x](delta_x)
                    + sum_{y: y~x} J_{xy}(delta_y(t) + rho_y^eq)

The coupling term splits into a time-dependent part J_{xy}(delta_y(t))
(which decays by the inductive hypothesis) and a constant part
J_{xy}(rho_y^eq) (the coupling drive from neighbors' equilibria). Define:

    f_x^dyn(t) = sum_{y: y~x} J_{xy}(delta_y(t))     (decaying forcing)
    f_x^eq     = sum_{y: y~x} J_{xy}(rho_y^eq)        (constant forcing)

The constant forcing f_x^eq shifts the effective fixed point of the combined
dissipator + coupling system at site x. Let rho_x*be the actual steady state
(D_x(rho_x*) + f_x^eq + [-i[h_x, .]]rho_x* = 0). Redefine:

    delta_x'(t) = rho_D(x, t) - rho_x*

Then delta_x' satisfies a linear ODE with only the decaying forcing f_x^dyn,
and the spectral gap of the combined generator [-i[h_x,.] + D_x + f_x^eq]
is bounded below by lambda - deg(x) J (provided lambda > D_max J, which is
the assumption that dissipation dominates coupling at each site).

Under this assumption, the inductive bound proceeds:

Since y ~ x implies y is in some layer L_j with j <= k, the inductive
hypothesis gives:

    ||J_{xy}(delta_y(t))||_1 <= ||J_{xy}||_{1->1} * ||delta_y(t)||_1
                               <= J * A_k (1 + t)^k e^{-lambda t}

where ||J_{xy}||_{1->1} <= J (coupling axiom (b)). With in-degree deg(x):

    ||f_x^dyn(t)||_1 <= deg(x) * J * A_k (1 + t)^k e^{-lambda t}

By variation of parameters for the linear ODE with decaying forcing:

    ||delta_x'(t)||_1 <= e^{-lambda_eff t} ||delta_x'(0)||_1
                          + integral_0^t e^{-lambda_eff(t-s)} ||f_x^dyn(s)||_1 ds

where lambda_eff = lambda - D_max J > 0 (by assumption). Following the same
integral bound as before:

    ||delta_x'(t)||_1 <= A_{k+1} (1 + t)^{k+1} e^{-lambda_eff t}

where A_{k+1} = max_{x in L_{k+1}} ||delta_x'(0)||_1 + D_max J A_k / (k+1).

**Conclusion.** The DYNAMICAL contribution to I decays:

    I(t) - I_eq <= C_dyn (1 + t)^K e^{-lambda_eff t} -> 0

Therefore:

    I(t) -> I_eq   as t -> infinity

where I_eq = sum_{(a,b)} ||r_{b,a}(rho_b^eq) - rho_a^eq||_1 is the static
equilibrium inconsistency.

For **uniform depolarizing** (rho_x^eq = I/d_x for all x): I_eq = 0 since
r_{b,a}(I/d_b) = I/d_a. So I(t) -> 0. The coupling constant terms
f_x^eq = sum J_{xy}(I/d_y) also vanish if the coupling preserves the
maximally mixed state (which holds for Hermiticity-preserving coupling
applied to I/d).

For **heterogeneous dissipation**: I_eq may be nonzero. The dynamical
evolution I(t) converges to the static baseline I_eq.

The convergence rate is eventually dominated by the exponential
e^{-lambda_eff t}, with the polynomial (1+t)^K representing the
layer-by-layer cascade delay.

QED.

**Remark on the bound.** The polynomial factor (1+t)^K arises because each
layer must wait for its input layer to decay before its own coupling input
vanishes. For a single-layer network (K=0), the decay is purely exponential.
For deep networks, there is a transient period of duration O(K/lambda_eff)
where the polynomial growth competes with exponential decay, after which the
exponential wins. This transient corresponds to the "information flush" time
for the feedforward cascade.

**Remark on the constant C.** The constant C_dyn depends on the initial
conditions, coupling strength J, equilibrium inconsistency, and network
topology. In the worst case, A_K grows exponentially in the maximum
in-degree D_max (through the recurrence A_{k+1} = ... + D_max J A_k / (k+1)).
The asymptotic convergence I(t) -> I_eq holds for any fixed finite depth K
and bounded degree, but the constant C_dyn is not uniform in network size.
This bound addresses the regime of fixed finite K and bounded D_max, which
covers biologically plausible feedforward cascades.

**Remark on the dissipation-dominance assumption.** The proof requires
lambda > D_max J (dissipation stronger than total coupling input at each
site). This is physically reasonable for neural systems with strong local
decoherence and moderate coupling, but breaks down in the strong-coupling
limit. When lambda ~ D_max J, the effective gap lambda_eff approaches zero
and the decay rate degrades. When lambda < D_max J, the proof does not
apply — coupling can in principle sustain deviations even on acyclic graphs.
However, the no-go for uniform depolarizing (Section 3.6) shows that the
decay holds for any lambda > 0 in the uniform case, without the
dissipation-dominance assumption. The general case (site-dependent
dissipation, strong coupling, acyclic graph) remains open.

### 3.4 Argument for (iv): Recurrent maintenance

**Status: Research conjecture. The general "for generic H" claim is open.**

**Setup.** G_S has a cycle C: v_0 -> v_1 -> ... -> v_m -> v_0. The coupling
J_{v_i, v_{i+1}} has strength J > 0 along each edge of C.

**Physical argument.** The coupling generates correlations between
neighboring states. In a cycle, correlations propagate around the loop:
v_0 influences v_1, which influences v_2, ..., which influences v_0.
This feedback loop continuously regenerates correlations.

The depolarizing channel destroys correlations at rate lambda per time step.
For the cycle to maintain steady-state correlations, the round-trip
regeneration must overcome the round-trip dissipation:

    Regeneration per cycle ~ J^m (m coupling steps)
    Dissipation per cycle ~ lambda * m (m depolarization steps)

For sufficiently small lambda/J, regeneration wins and correlations persist.

**Known positive results:**

- Znidaric (2010) constructs explicit Lindblad dynamics on spin chains with
  boundary driving where the steady state is entangled. The entanglement
  persists for all lambda below a critical value.
- Prosen (2008) shows that certain quadratic Lindblad systems on cyclic
  graphs have exactly solvable steady states with nonzero entanglement.

**What is NOT proven:**

- That ALL cyclic graphs with nonzero coupling have I* > 0. Some specific
  coupling structures may produce separable steady states even on cycles.
- A quantitative lower bound on I* as a function of J, lambda, and cycle
  length m.
- The claim "for generic H" needs measure-theoretic precision: generic in
  what topology on the space of coupling superoperators?

**Clarification: I* > 0 means compositional inconsistency, not necessarily
entanglement.**The steady state may have I* > 0 due to the coupled local
dynamics producing states that are incompatible under the presheaf restriction
maps, even if the individual bipartite reduced states are separable. The
Znidaric construction produces genuinely entangled steady states, but the
theorem only requires I* > 0 (marginal incompatibility), which is a weaker
condition.

**Honest assessment:** Part (iv) as stated is too strong. A defensible version:

> **(iv-weak) Recurrent maintenance (Existence).** There exist coupling
> superoperators {J_{xy}} on a cyclic graph such that, for sufficiently
> small lambda > 0, the steady-state marginal inconsistency I* > 0.

This is provable from Znidaric's construction. The upgrade from "there exist"
to "for generic" requires additional work.

### 3.5 Proof of (v): Critical threshold (conditional on (iv))

Assuming (iv) (or (iv-weak)): for some coupling configuration on a cyclic
graph, there exists a steady state with I*(lambda_0) > 0 at some reference
decoherence rate lambda_0.

Define f(lambda) = I* at decoherence rate lambda (the steady-state marginal
inconsistency as a function of the decoherence parameter).

From the structure of the local master equation:

- f(0) = I*(0) > 0 (coupling generates correlations, no dissipation)
- f is continuous in lambda (perturbation theory for Lindblad steady states)
- f(1) = 0 (at lambda = 1, the depolarizing channel instantly maps every
  state to I/d, and I/d has I = 0)

By the intermediate value theorem, there exists lambda_c in (0, 1) such that:

    f(lambda) > 0 for lambda < lambda_c
    f(lambda_c) = 0

**Caveat:** The transition may not be sharp. f(lambda) could decay smoothly
to 0 without a sharp threshold. The "critical lambda_c" may be a crossover
rather than a phase transition. For a genuine phase transition, one needs
non-analyticity of f at lambda_c, which requires taking a thermodynamic limit
(infinite system size). For finite neural systems, the transition is always a
smooth crossover.

For practical purposes (propofol), a crossover suffices: there is a lambda
range where I* drops below the functional threshold I_min. Whether this is a
sharp transition or a smooth decline does not change the prediction.

QED (conditional on (iv)).

### 3.6 No-go theorem: Uniform depolarizing forces I* = 0 (v5)

**Theorem (Uniform Depolarizing No-Go).** If D_x(rho) = lambda(I/d_x - rho)
for all x (uniform depolarizing dissipation) and the coupling is mean-field
Hamiltonian:

    J_{xy}(rho_y) acts as effective rotation on rho_x depending on rho_y

then I* = 0 for ANY graph topology, any coupling strength, any lambda > 0.

**Proof.** Work in Bloch representation. Each local state rho_x = (I +
r_x . sigma) / d_x. The deviation from maximally mixed is encoded in the
Bloch vector r_x. The master equation in Bloch form is:

    dr_x/dt = B_eff({r_y}_{y~x}) x r_x - lambda r_x

where B_eff x r_x denotes the cross product (Hamiltonian precession from
mean-field coupling) and -lambda r_x is the depolarizing contraction.

Define the global Lyapunov function:

    V(t) = sum_x |r_x(t)|^2

Computing the time derivative:

    dV/dt = 2 sum_x r_x . dr_x/dt
          = 2 sum_x r_x . (B_eff x r_x) - 2 lambda sum_x |r_x|^2
          = 0 - 2 lambda V
          = -2 lambda V

The cross product term vanishes identically: r . (B x r) = 0 for any
vectors r, B (the cross product is always orthogonal to both factors).

Therefore V(t) = V(0) e^{-2 lambda t} -> 0 for any lambda > 0.

All Bloch vectors converge to zero. All local states converge to I/d.
Since I/d is globally consistent (partial trace of I/d_b gives I/d_a),
the steady-state inconsistency I* = 0.

**This holds for ANY graph topology** (feedforward, recurrent, complete
graph, etc.), ANY coupling strength, and ANY local Hamiltonians. The
uniform depolarizing channel is too aggressive: it provides uniform damping
that the energy-conserving coupling cannot overcome.

QED.

**Corollary.** Part (iv) (I* > 0 for recurrent networks) is impossible
under uniform depolarizing dissipation. Heterogeneous site-dependent
dissipation (Section 1.7) is necessary, not merely convenient.

### 3.7 Proof of (iv-b): 2-site recurrent maintenance under heterogeneous dissipation (v5)

**Setup.** Two qubits A, B in a cycle (A ~ B, B ~ A). Dissipators:

    D_A: amplitude damping, L_A = sqrt(gamma) sigma_-
         Fixed point: rho_A^eq = |0><0|, Bloch vector m_A^eq = (0, 0, -1)

    D_B: amplitude pumping, L_B = sqrt(gamma) sigma_+
         Fixed point: rho_B^eq = |1><1|, Bloch vector m_B^eq = (0, 0, +1)

Coupling: XX Hamiltonian in mean-field approximation:

    H_eff(rho_neighbor) = g (⟨sigma_x⟩_neighbor sigma_x + ⟨sigma_y⟩_neighbor sigma_y)

where g is the coupling strength and gamma is the dissipative rate.

**Bloch equations.** In Bloch representation (m = (m_x, m_y, m_z)):

Site A (amplitude damping + mean-field from B):

    dm_A^x/dt = -2g m_B^y m_A^z - (gamma/2) m_A^x
    dm_A^y/dt = 2g m_B^x m_A^z - (gamma/2) m_A^y
    dm_A^z/dt = 2g(m_B^y m_A^x - m_B^x m_A^y) - gamma(m_A^z + 1)

Site B (amplitude pumping + mean-field from A):

    dm_B^x/dt = -2g m_A^y m_B^z - (gamma/2) m_B^x
    dm_B^y/dt = 2g m_A^x m_B^z - (gamma/2) m_B^y
    dm_B^z/dt = 2g(m_A^y m_B^x - m_A^x m_B^y) - gamma(m_B^z - 1)

**Equilibrium without coupling (g = 0).** m_A = (0, 0, -1), m_B = (0, 0, +1).
This is a fixed point of the full system for all g. But is it stable?

**Linear stability analysis.** Perturb: m_A = (0,0,-1) + (a, b, c),
m_B = (0,0,+1) + (d, e, f), with |a|, |b|, ..., |f| << 1.

Linearizing (keeping only first-order terms):

z-components: dc/dt = -gamma c, df/dt = -gamma f.
Both decay exponentially. Stable.

Transverse components decouple into two 2x2 blocks:

Block 1 (a, e):  da/dt = 2g e - (gamma/2) a
                  de/dt = 2g a - (gamma/2) e

    Eigenvalues: -(gamma/2) ± 2g

Block 2 (b, d):  db/dt = -2g d - (gamma/2) b
                  dd/dt = -2g b - (gamma/2) d

    Eigenvalues: -(gamma/2) ± 2g

**Critical coupling.** The heterogeneous equilibrium is stable iff all
eigenvalues have negative real part:

    -(gamma/2) + 2g < 0  iff  g < gamma/4

**Bifurcation at g_c = gamma/4:**

- For g < g_c: heterogeneous equilibrium is stable. All perturbations
  decay. Steady state: m_A = (0,0,-1), m_B = (0,0,+1).
  The inconsistency I*depends on whether these equilibria are compatible
  under the presheaf restriction (they may have nonzero I* already due
  to heterogeneous equilibria being incompatible).

- For g > g_c: heterogeneous equilibrium is UNSTABLE. Eigenvalue
  -(gamma/2) + 2g > 0 drives transverse Bloch components to grow.
  The system settles to a NEW steady state with m_A^x, m_B^x != 0
  (nonzero transverse magnetization from the XX coupling).
  At the new steady state, I* > 0 because the coupling has created
  correlations that the dissipators alone do not produce.

**The new steady state (g > g_c).** The nonlinear system is bounded
(|m| <= 1 for physical density matrices). The instability at g = g_c
is a supercritical pitchfork bifurcation: two new stable fixed points
emerge continuously from the unstable equilibrium. The transverse
components grow as sqrt(g - g_c) near the bifurcation.

At the new fixed point, the transverse Bloch components satisfy (by
setting dm/dt = 0 in the nonlinear equations) a self-consistency
condition. The transverse magnetization creates coupling-induced
correlations that are NOT present in the uncoupled equilibria.

**Conclusion.**

    g_c = gamma / 4

For g < g_c: heterogeneous equilibrium is stable. I_cross = I_eq = 2
(from anti-aligned equilibria). No coupling-driven deviation.

For g > g_c: heterogeneous equilibrium is unstable (pitchfork bifurcation).
New steady state has transverse magnetization ~ sqrt(g - g_c). Coupling
homogenizes the local states, so I_cross DECREASES below I_eq:

    I_cross(g) = I_eq - O(sqrt(g - g_c))    for g slightly above g_c

The critical ratio g/gamma = 1/4 is an explicit, computable threshold.

**Important caveat (v6).** The bifurcation creates nontrivial mean-field
dynamics but does NOT create I > 0 under the cross-site coboundary
definition — the heterogeneous equilibria already provide I_eq > 0.
Coupling REDUCES I_cross by making local states more similar. The
quantity that increases at g_c is the mean-field-vs-full-quantum
discrepancy I_mf (Section 3.8). See Section 3.8 for the full numerical
analysis and the distinction between I_cross and I_mf.

QED (for the bifurcation; the interpretation of I is refined in Section 3.8).

### 3.8 Numerical verification and the I_cross vs I_mf distinction (v6)

**Setup.** The 2-site system of Section 3.7 (amplitude damping at A,
pumping at B, XX coupling strength g, dissipation rate gamma = 1)
is solved both in mean-field (Bloch ODE) and exactly (full 2-qubit
Liouvillian). Two inconsistency measures are compared:

**I_cross = ||rho_B* - rho_A*||_1** (cross-site coboundary). This is
what the consciousness.py code computes for same-dimension covering
relations, where the restriction map is the identity.

**I_mf = ||Tr_B(rho_AB) - rho_A^mf||_1 + ||Tr_A(rho_AB) - rho_B^mf||_1**
(mean-field discrepancy). The difference between the true quantum marginals
and the mean-field local states.

**Numerical results** (gamma = 1, g_c = 0.25):

| g/g_c | I_cross | I_mf  | Concurrence | Interpretation |
|-------|---------|-------|-------------|----------------|
| 0.0   | 2.00    | 0.00  | 0.00        | No coupling: anti-aligned equilibria give maximal I_cross |
| 0.4   | 2.00    | 0.28  | 0.28        | Subcritical: coupling creates quantum correlations (I_mf > 0) but doesn't move mean-field equilibria |
| 0.8   | 2.00    | 0.78  | 0.29        | Near threshold: I_mf growing, I_cross still maximal |
| 1.04  | 1.97    | 1.09  | 0.24        | Just above g_c: mean-field states start to move, I_cross begins to decrease |
| 2.0   | 1.41    | 1.54  | 0.00        | Strong coupling: I_cross decreasing (homogenization), I_mf still large, entanglement gone |
| 4.0   | 1.00    | 1.28  | 0.00        | Very strong coupling: I_cross → 1, both measures declining |

**Key finding: I_cross and I_mf measure different physics.**

1. **I_cross (heterogeneity measure):** Maximal (= 2) whenever the
   equilibria are anti-aligned and coupling is subcritical. Coupling
   REDUCES I_cross by homogenizing the local states. The bifurcation
   at g_c marks where this erosion begins, not where I becomes nonzero.

2. **I_mf (correlation measure):** Zero at g = 0, grows monotonically
   through g_c. Measures the quantum correlations that the mean-field
   product-state approximation misses. This is the dynamically
   interesting quantity: it captures what coupling ADDS, not what
   heterogeneity provides for free.

**Structural conclusion:** The original theorem narrative was inverted.
The bifurcation at g_c does not CREATE marginal inconsistency — the
heterogeneous equilibria provide that for free. The bifurcation marks
where coupling begins to ERODE the pre-existing heterogeneous
inconsistency while simultaneously building coupling-driven
correlations (I_mf).

**The correct decomposition** (formalized in Section 1.4):

    I(rho_D*) = I_eq + I_coupling

where I_eq = I({rho_x^eq}) is the equilibrium inconsistency from differing
fixed points (present even without coupling, even in feedforward networks),
and I_coupling = I(rho_D*) - I_eq is the coupling-induced change (Section
1.4). In the 2-site system, I_coupling < 0 above g_c: coupling REDUCES
the total inconsistency by homogenizing states.

**This refines the theorem:** integration in the dynamical sense requires
I_coupling != 0, which requires nonzero coupling. The bifurcation at g_c
marks where I_coupling transitions from zero (subcritical: coupling
preserves heterogeneous equilibrium exactly) to negative (supercritical:
coupling homogenizes). The mean-field discrepancy I_mf captures the
complementary phenomenon: coupling-driven correlations invisible to the
product-state description.

**Verification code:** `verify_bifurcation.py` in the consciousness_code
directory. Reproduces all numerical results above.

---

## 4. How This Kills the Adversarial Counterexamples

### 4.1 "Feedforward DAGs with adversarial states produce nonzero I"

**True but irrelevant.** The adversarial test assigned arbitrary density
matrices to events, ignoring dynamics. Under the local master equations with
decoherence (lambda > 0), Part (iii) argues that I -> 0 for feedforward
networks. The adversarial states are not dynamically accessible -- no local
Lindblad process on a feedforward network produces them in steady state.

Part (iii) is now proven (v3): the inductive layer-by-layer decay bound
shows I(t) <= C(1+t)^K e^{-lambda t} -> 0 for any finite-depth feedforward
network with lambda > 0. The adversarial states are not dynamically
accessible in steady state.

### 4.2 "Recurrent networks with identical states produce I = 0"

**True but dynamically unstable.** The adversarial test assigned identical
states to all events. Under the local master equations with nonzero coupling
(J > 0), the identical-state configuration is NOT a steady state (unless the
coupling preserves it, which is non-generic). Small perturbations grow under
the coupling dynamics, driving the system toward a steady state with I* > 0.

**Remaining vulnerability:** This argument depends on Part (iv), which is a
conjecture. If the steady state turns out to be separable for the specific
coupling structure, this counterexample stands.

### 4.3 "Phi-I correlation has a purity confound"

The purity gradient IS the mechanism. Both I and Phi are driven by the
decoherence-coupling balance. High purity (coherent states) produces both
high I and high Phi. Low purity (mixed states) produces both low I and low Phi.

But the red-team is correct that this correlation alone does not establish
causal direction. The theorem (Parts (i)-(v)) provides the causal mechanism:
coupling generates inconsistency, decoherence suppresses it, feedback
sustains it. The Phi-I correlation is a consequence of these dynamics, not
an independent claim.

---

## 5. The Propofol Prediction

### 5.0 Epistemic status

**This section presents an encouraging numerical consistency check, not a
validated prediction.** It has 3 free parameters and reproduces a known
range. A reviewer will correctly identify this as post hoc. The prediction
becomes genuinely falsifiable only when parameters are independently fixed.

### 5.1 Setup

Propofol acts primarily as a GABA_A receptor potentiator, increasing inhibitory
neurotransmission. In the framework:

- **Awake state:** lambda_0 ~ 0.1-0.3 (baseline decoherence from environmental
  noise, metabolic fluctuations)
- **Propofol effect:** lambda increases with propofol concentration [P]
- **Loss of consciousness:** occurs when I drops below I_min

### 5.2 Mapping lambda to propofol concentration

The pharmacokinetic model (Marsh model, Schnider model) gives the effect-site
concentration Ce as a function of infusion rate. The pharmacodynamic model
relates Ce to the probability of unconsciousness via a Hill equation:

    P(unconscious | Ce) = Ce^gamma / (EC50^gamma + Ce^gamma)

where EC50 ~ 3.4 ug/ml (propofol) and gamma ~ 3 (Hill coefficient).

In the framework:

    lambda(Ce) = lambda_0 + (1 - lambda_0) * Ce^gamma / (EC50^gamma + Ce^gamma)

At Ce = EC50: lambda = lambda_0 + (1 - lambda_0)/2

### 5.3 The consistency check

From Part (v) (conditional on Part (iv)):

    At lambda_c: I* drops below I_min

The Perturbational Complexity Index (PCI) is an empirical measure of cortical
integration. Casali et al. (2013) found:

    PCI_threshold ~ 0.31 (separates conscious from unconscious)

**Hypothesis (unproven):** PCI is proportional to normalized I:

    PCI ~ I*(lambda) / I*(0)

This identification is NOT derived from any first principle. It is assumed
for the purpose of extracting a numerical prediction. The assumption could
be wrong -- PCI could be a nonlinear function of I, or could depend on other
variables entirely. Without this assumption, no numerical prediction follows.

Under this assumption:

    PCI_threshold = 0.31 implies I*/I*(0) = 0.31

If the depolarizing suppression (Part (ii)) were the dominant effect on the
steady state (which it is not exactly -- see the caveat in Section 3.2):

    0.31 ~ 1 - lambda_c  =>  lambda_c ~ 0.69

From the Hill equation with EC50 = 3.4 ug/ml and gamma = 3:

    0.69 = lambda_0 + (1 - lambda_0) * Ce_c^3 / (3.4^3 + Ce_c^3)

Solving for Ce_c with lambda_0 = 0.2 (estimated baseline decoherence):

    0.69 - 0.2 = 0.8 * Ce_c^3 / (39.304 + Ce_c^3)
    0.49/0.8 = Ce_c^3 / (39.304 + Ce_c^3)
    0.6125 = Ce_c^3 / (39.304 + Ce_c^3)
    0.6125 * 39.304 + 0.6125 * Ce_c^3 = Ce_c^3
    24.074 = 0.3875 * Ce_c^3
    Ce_c^3 = 62.13
    Ce_c = 3.96 ug/ml

**Result:** Ce_c ~ 4.0 ug/ml.

**Comparison with data:** The measured EC50 for loss of consciousness under
propofol is 3.4-4.1 ug/ml depending on the study and the endpoint used
(loss of verbal response, loss of eyelash reflex, BIS < 60). The computed
value falls within this range.

**Honest assessment:** With 3 free parameters (lambda_0, I_min/I*(0), gamma),
matching a range of width 0.7 ug/ml is not strong evidence. The consistency
is encouraging but not probative. Any monotonic model with a threshold would
produce a number in roughly the same range given similar parameters.

### 5.4 Path to genuine falsifiability

The prediction becomes parameter-free if:

- lambda_0 is measured independently from resting-state EEG complexity
- I_min/I*(0) is calibrated against TMS-EEG data in wakeful subjects
- gamma is taken from pharmacokinetic literature (already external)

The strongest test: measure lambda_0 per patient from resting-state PCI,
compute the predicted Ce_c per patient, and compare to the actual propofol
dose at which each individual patient loses consciousness. This gives a
per-patient prediction, not just a population average.

If the per-patient predictions systematically miss, the model is falsified.

---

## 6. What This Theorem Does NOT Prove

1. **Not a consciousness theory.** The theorem establishes mathematical
   properties of a formal model (local Lindblad dynamics on a presheaf).
   The identification of I(rho) > 0 with consciousness is a **hypothesis**,
   not a theorem. What the mathematics proves: (a) feedforward cannot
   sustain integration (Part (iii)); (b) uniform decoherence kills
   integration on any topology (Part (iv-a)); (c) recurrence +
   heterogeneous dissipation CAN sustain it on the 2-site cycle (Part
   (iv-b)). The general case beyond 2 sites remains a conjecture.
   Whether I IS consciousness or merely a correlate is not a mathematical
   question.

2. **Not a quantum-brain theory.** The formalism uses quantum state spaces
   (density matrices, partial traces, Hilbert spaces). This is an
   **information-theoretic modeling choice**, not a claim about sustained
   quantum coherence in biological neural tissue. Density matrices are the
   natural mathematical objects for describing systems with incomplete
   information -- classical probability distributions are a special case.
   The presheaf structure applies to any system where local descriptions
   may not compose to a global description. The specific physical substrate
   (quantum, classical, or other) is a separate empirical question.

3. **Not proven that H^1 of any sheaf is involved.** The quantity I is the
   coboundary norm, not a cohomology class. The connection to sheaf
   cohomology is indirect (Section 0.5). Future work should clarify whether
   the actual H^1 of a suitably defined sheaf captures the same physics.

4. **Two kinds of inconsistency (v6).** Heterogeneous equilibria provide
   a STATIC baseline I_eq > 0 for free — even without coupling, even in
   feedforward networks. Coupling provides DYNAMIC correlations (I_mf > 0)
   but actually REDUCES the cross-site coboundary I_cross by homogenizing
   local states. The consciousness-relevant quantity is I_coupling (what
   coupling adds), not I_equilibrium (what heterogeneity gives for free).
   Uniform depolarizing forces BOTH components to zero (Section 3.6).

5. **Heterogeneous dissipation is necessary but not sufficient.** Different
   brain regions must have genuinely different noise characteristics
   (testable prediction). But heterogeneity alone gives only static
   baseline inconsistency — dynamically maintained coupling-driven
   integration requires recurrence AND coupling above threshold.

6. **The bifurcation refines, not creates, consciousness.** The pitchfork
   at g_c = gamma/4 marks a qualitative change in coupling dynamics
   (symmetry breaking), not the I > 0 threshold. It represents a phase
   transition in the NATURE of integration, not its onset.

---

## 7. Epistemic Status

| Claim | Confidence | Basis |
|-------|-----------|-------|
| Part (i): Non-interacting -> I* = I_eq | **High** (proven) | Decoupled ODEs; each site relaxes to own equilibrium |
| Part (ii): Depolarizing suppression | **High** (proven) | Algebraic identity on state assignments |
| Part (iii): Feedforward decay I(t) -> I_eq | **High** (proven, uniform depol.); **Medium-High** (site-dependent, lambda > D_max J) | Inductive layer-by-layer bound; dissipation-dominance needed for site-dependent case |
| Part (iv-a): Uniform depolarizing -> I* = 0 on all graphs | **High** (proven) | Lyapunov function V = sum \|r_x\|^2; cross product orthogonality |
| Part (iv-b): 2-site cycle maintenance under heterogeneous dissipation | **High** (proven) | Linear stability analysis; pitchfork bifurcation at g_c = gamma/4 |
| Part (iv-c): General cyclic maintenance | **Low-Medium** (conjecture) | Extends Part (iv-b); no proof for K >= 3 |
| Part (v): Critical threshold (2-site) | **High** (proven) | IVT from Parts (ii) + (iv-b); g_c = gamma/4 |
| Part (v): Critical threshold (general) | **Medium** (conditional on iv-c) | IVT argument; conditional on general maintenance |
| I = 0 iff globally consistent | **High** (proven) | Edgewise consistency => global consistency on posets |
| I_coupling is the consciousness-relevant quantity | **Medium** (hypothesis) | Structural argument; not empirically validated |
| Propofol prediction Ce_c ~ 4.0 ug/ml | **Low-Medium** (consistency check) | 3 free parameters; post hoc; within data range |
| PCI proportional to normalized I | **Low** (unproven hypothesis) | Assumed for numerical extraction; no derivation |
| Heterogeneous dissipation necessary for sustained I* | **High** (proven for depolarizing model) | Part (iv-a) no-go; open for realistic Lindbladians |
| Density matrix formalism is substrate-agnostic | **High** (by design) | Classical distributions are special case of density matrices |

---

## 8. Notation Summary

| Symbol | Meaning |
|--------|---------|
| N = (E, <=) | Causal set (finite poset) |
| Q | Quantum presheaf: Caus(N)^op -> Hilb |
| d(x) | Dimension of Q(x) |
| r_{b,a} | Restriction map (partial trace) Q(b) -> Q(a) |
| rho_D(x,t) | Locally evolved state at event x, time t |
| L_x | Local Lindbladian at event x |
| h_x | Local Hamiltonian at event x |
| J_{xy} | Coupling superoperator from y to x |
| lambda | Decoherence rate (depolarizing channel) |
| I(rho) | Marginal inconsistency functional |
| I_eq | Equilibrium inconsistency: I({rho_x^eq}) |
| I_coupling | Coupling-induced inconsistency: I(rho_D*) - I_eq |
| G_S | Spatial connectivity graph |
| I* | Steady-state marginal inconsistency: I(rho_D*) |
| lambda_c | Critical decoherence rate |
| I_min | Minimum integration threshold |
| PCI | Perturbational Complexity Index (empirical) |

---

## Appendix A: Relationship to the FSP Papers

The marginal inconsistency I(rho) is the consciousness-domain analog of the
coboundary norm ||delta sigma||_{Z_2} in Paper 1 (FSP Classification).

### A.1 Core correspondence (Papers 1-4)

| FSP (Papers 1-4) | Consciousness (Paper 5) |
|-------------------|------------------------|
| Lattice graph G | Neural causal set N |
| Z_2 sign cocycle | Density matrix presheaf Q |
| Coboundary norm ||delta sigma|| | Marginal inconsistency I(rho) |
| Sign-problem-free iff ||delta sigma|| = 0 | Unconscious iff I = 0 |
| Gauge transform (basis rotation) | Depolarizing channel |
| Semicausal channel monotonicity | Depolarizing suppression (Part ii) |
| Orbit reduction | Coarse-graining of neural set |

The connection is structural: both domains use a presheaf coboundary norm as
a monotone quantity under natural transformations. Paper 4's Theorem 1
(monotonicity under semicausal channels) is used directly in the proof of
Part (ii). However, the coefficient systems differ -- Z_2 cochains in FSP
versus trace-class operators in consciousness -- so the analogy is
structural, not a literal identification of the two theories.

### A.2 Downstream papers (14-16)

This theorem is the load-bearing wall for four downstream papers that
instantiate its structure into other domains:

| Paper | Domain | What it instantiates | Key structural addition |
|-------|--------|---------------------|------------------------|
| 11 | FTL causal obstruction | Acyclic/cyclic dichotomy on extended posets | Discrete {0,1}/Z coefficients; beta_1 as cycle counter; Tier A only |
| 14 | Black hole information | Parts (i)-(v) on BH causal set | Different mechanism: irreversible restriction maps (horizon), not cycles |
| 15 | Dynamical sign problem | Parts (i)-(v) on lattice graph | Unifies Papers 1-4 via dynamics; connects to thimble regimes |
| 16 | Unreasonable effectiveness | Abstract presheaf generalization | Tier A (static, normed additive) vs Tier B (dynamical, Banach); Rosetta Theorem |

**Paper 11 (FTL Causal Obstruction)** maps the acyclic/cyclic dichotomy
(Parts iii vs iv) onto FTL physics: adding superluminal links to a causal
set may create directed cycles (CTCs). Bidirectional links always violate
antisymmetry (no-go theorem); unidirectional links may be safe. Uses
beta_1(G_F) as the cycle counter — the same topological invariant as
Paper 1. Key structural difference: discrete coefficients ({0,1}/Z) place
the FTL domain in Paper 16's Tier A (static) only; DSA Parts (iii)-(v)
are structural parallels, not theorem instances.

**Paper 14 (Black Hole Information Paradox)** translates the five parts into
statements about the information deficit across the horizon. Key structural
observation: the black hole uses IRREVERSIBLE RESTRICTIONS (partial trace
loses interior degrees of freedom) rather than CYCLES (topological feedback)
to sustain I > 0. This is a different instantiation mechanism from the sign
problem. Paper 14 classifies proposed resolutions (unitarity, remnant,
firewall, ER=EPR) by their I(t) trajectory.

**Paper 15 (Dynamical Sign Problem)** instantiates the five parts back into
the lattice physics domain where the coboundary norm originated. The spatial
connectivity graph G_S (Section 1.6) is the directed coupling graph of
Lindbladian interactions, which may differ from the undirected lattice graph
G. The feedforward/recurrent classification refers to G_S, not G. Paper 15
explains Paper 2's three temperature regimes (A: subcritical, B: sustained,
C: washed-out) via the critical threshold g_c.

**Paper 16 (Unreasonable Effectiveness)** abstracts this theorem to arbitrary
normed additive presheaves over posets. It identifies the scope boundary:
Parts (i)-(ii) hold for any normed additive category (Tier A, static), while
Parts (iii)-(v) require Banach coefficients with C₀-semigroup dynamics
(Tier B, dynamical). Paper 16 proves that the coboundary norm's reappearance
across domains is structurally forced by the presheaf structure, and
characterizes l^1 as the sharpest monotone among l^p norms.

### A.3 Full correspondence table

| Paper | Domain | Invariant | Coefficient | Key result |
|-------|--------|-----------|-------------|------------|
| 1 | Static sign classification | [sigma] in H^1(G; Z_2) | Z_2 | beta_1 = 0 => sign-free; orbit reduction |
| 2 | Thimble bridge | Thimble count | C (complex) | Forward supported; converse falsified |
| 3 | Adaptive search | Cancellation pairing | R (real) | Gauge-transform search |
| 4 | Channel stability | H^1_norm | B_1(H), ||.||_1 | Monotone under semicausal channels |
| **5** | **Dynamical integration** | **I(rho)** | **B_1(H), ||.||_1** | **Feedforward decays; recurrent sustains** |
| 11 | FTL causal obstruction | beta_1(G_F) | {0,1} / Z | Bidirectional => CTC; unidirectional may be safe |
| 14 | Black hole information | I(rho) on BH causal set | B_1(H), ||.||_1 | Horizon as directed obstruction; Page curve |
| 15 | Dynamical sign problem | I(rho) on lattice | B_1(H), ||.||_1 | Papers 1-4 unified via DSA dynamics |
| 16 | Unreasonable effectiveness | I(s) on abstract presheaf | Normed additive A | Cross-domain correspondence; Rosetta Theorem |

---

## Appendix B: Red-Team Response Log

### B.1 Point 3 (structural flaw): I(t) = 0 for global marginals

**Status: FIXED in v2.** Redefined rho_D as solutions to coupled local
master equations, not marginals of a global state. See Section 1.2.

### B.2 Point 4 (hidden assumption): restriction != marginalization

**Status: RESOLVED.** The restriction map r_{b,a} is the partial trace in
the presheaf. The dynamical state rho_D(a,t) is the locally evolved state.
These are different objects. I(t) measures the discrepancy between them.

### B.3 Point 6 (feedforward decay): needs real proof

**Status: FIXED in v3.** Part (iii) upgraded back to Theorem with rigorous
inductive proof. Layer-by-layer decay bound: ||delta_x(t)||_1 <= A_k(1+t)^k
e^{-lambda t} for events in layer k. Uses: (1) explicit ODE solution for
sources, (2) variation of parameters with exponentially decaying forcing for
subsequent layers, (3) contractivity of partial trace for the final bound
on I(t). No spectral gap argument needed -- direct computation suffices.

### B.4 Point 7 (recurrent maintenance): most fragile

**Status: ACKNOWLEDGED.** Part (iv) downgraded from Theorem to Conjecture.
"Generic H" claim weakened to existence statement (iv-weak), which is
provable from Znidaric (2010). Gap from existence to genericity documented.

### B.5 Point 8 (propofol prediction): post hoc

**Status: ACKNOWLEDGED.** Section 5 reframed as "consistency check" not
"prediction." Epistemic status warning added. Path to genuine falsifiability
documented.

### B.6 Point 9 (quantum in brain): positioning

**Status: ADDRESSED.** Section 6 explicitly states this is an
information-theoretic modeling choice, not a quantum-brain theory. Density
matrices model incomplete information; the formalism is substrate-agnostic.

### B.7 Point 2 (v3 review): I is not the global-gluing distance

**Status: FIXED in v3.** Section 0.3 rewritten to distinguish I (edgewise
sum) from D (global optimization). I is a faithful detector (I=0 iff global
consistency) but not the exact distance. Added discussion of QMA-completeness
of the quantum marginal problem. Design choice for I over D documented.

### B.8 Point 5 (v3 review): incompatibility != entanglement

**Status: FIXED in v3.** Section 0.5 and Section 3.4 now explicitly state
that I > 0 implies compositional inconsistency under the presheaf structure,
which is broader than bipartite entanglement. Entanglement implies I > 0 but
not conversely.

### B.9 Point 9 (v3 review): strongest version strips consciousness language

**Status: NOTED.** The mathematical core (coupled Lindblad dynamics on a
presheaf, trace-norm coboundary functional, decay/maintenance theorems) is
publishable independently. Consciousness interpretation is a corollary
hypothesis. Paper should be structured: math first, interpretation second.

### B.10 Point 2 (v4 review): trace-norm operator norm must be explicit

**Status: FIXED in v4.** Section 1.5 axiom (b) now reads ||J_{xy}||_{1->1}
<= J with explicit note that CP alone does not guarantee trace-norm
contraction.

### B.11 Point 3 (v4 review): C hides exponential dependence on degree

**Status: FIXED in v4.** Added remark after Part (iii) proof clarifying that
C depends exponentially on D_max in worst case, and the bound addresses fixed
finite K with bounded degree.

### B.12 Point 8 (v4 review): "not a metaphor" is too strong

**Status: FIXED in v4.** Appendix A now says "structural" rather than "not a
metaphor", and explicitly notes the different coefficient systems (Z_2 vs
trace-class operators).

### B.13 Point 10 (v4 review): "information inaccessible" is not proven

**Status: FIXED in v4.** Section 0.4 now identifies "irreducible integration"
as a hypothesis, not a derivation. Compositional inconsistency does not
automatically imply operational inaccessibility without additional arguments.

### B.14 v5 self-red-team: CP + J(I/d)=0 forces J=0

**Status: FIXED in v5.** The coupling axioms (a) CP + (c) J(I/d)=0 were
mutually inconsistent. Proof: Kraus form J(X) = sum V_k X V_k^dag, then
J(I) = sum V_k V_k^dag = 0 forces all V_k = 0. Axiom (a) weakened from
CP to Hermiticity-preserving. Axiom (c) dropped.

### B.15 v5 self-red-team: Uniform depolarizing no-go

**Status: FIXED in v5.** The Lyapunov function V = sum |r_x|^2 satisfies
dV/dt = -2 lambda V under uniform depolarizing + mean-field coupling. This
forces I* = 0 on ANY graph. Part (iv) was impossible under the v2-v4 model.
Model revised to site-dependent dissipation. No-go documented as Part (iv-a).

### B.16 v5: 2-site recurrent maintenance proven

**Status: PROVEN in v5, REINTERPRETED in v6.** For 2-qubit cycle with
heterogeneous boundary driving and XX coupling, linear stability analysis
gives g_c = gamma/4 as explicit bifurcation threshold. However, numerical
verification (v6) revealed that I_cross (cross-site coboundary) is MAXIMAL
below the bifurcation and DECREASES above it. The bifurcation does not
create I > 0 — heterogeneous equilibria provide that for free. The
coupling-driven correlations (I_mf) are a separate quantity.

### B.17 v6: I_cross vs I_mf — the restriction map matters

**Status: IDENTIFIED in v6.** Numerical verification revealed two distinct
inconsistency measures with opposite behavior at the bifurcation:

- I_cross = ||rho_B*- rho_A*||_1 (same-dim coboundary) is maximal at
  g = 0 and DECREASES with coupling. This is what the code computes.
- I_mf (full quantum vs mean-field) is zero at g = 0 and INCREASES
  with coupling. This measures dynamical correlations.

The v5 claim "coupling sustains I > 0" was based on conflating these two
quantities. The corrected picture: heterogeneity provides baseline I,
coupling modulates it (up for I_mf, down for I_cross). The bifurcation
marks a qualitative change in the dynamics, not the I > 0 threshold.

The consciousness-relevant quantity is I_coupling = I_mf (what coupling
adds beyond product-state description), not I_equilibrium (what different
resting states give for free).

### B.18 v8: Part (i) proof used uniform depolarizing despite v5 model revision

**Status: FIXED in v8.** Part (i) proof (Section 3.1) still used D(rho) =
lambda(I/d - rho) as the dissipator, despite v5 changing the model to
site-dependent dissipation. Fixed: proof now uses general D_x with fixed
point rho_x^eq and spectral gap lambda_x. Uniform depolarizing recovered as
special case. Heterogeneous case explicitly addressed (I* = I_eq may be
nonzero).

### B.19 v8: Part (iii) proof used dropped axiom (c)

**Status: FIXED in v8.** Part (iii) proof (Section 3.3) used J_{xy}(I/d_y) = 0
(coupling axiom (c)), which was explicitly dropped in v5 (Section 1.5). Fixed:
proof now uses deviation from site-specific equilibrium rho_x^eq, splits
coupling into decaying dynamic forcing and constant equilibrium forcing.
Requires dissipation-dominance assumption (lambda > D_max J) for the general
case. Remark added on this assumption's scope.

### B.20 v8: Missing epistemic status table

**Status: FIXED in v8.** Added Section 7 (Epistemic Status) with confidence
levels for all claims, matching the format used in Papers 14-16.

### B.21 v8: Appendix A only covered Papers 1-4

**Status: FIXED in v8.** Appendix A extended with Sections A.2 (downstream
papers 14-16 descriptions) and A.3 (full correspondence table across all
eight papers). Paper 14's different mechanism (irreversible restrictions vs
cycles) explicitly noted.

---

## Appendix C: What Needs to Be Done Next

### C.1 [DONE] Rigorous proof of Part (iii)

Completed in v3 via inductive layer-by-layer decay bound. No spectral gap
or Lieb-Robinson machinery needed — direct ODE analysis suffices.

### C.2 Strengthen Part (iv) beyond existence

- Identify the class of coupling superoperators guaranteeing I* > 0
- Compute quantitative lower bound on I* in terms of J, lambda, cycle length
- Determine if "generic" can be given measure-theoretic meaning

### C.3 [PARTIAL] Computational verification

- [DONE] verify_bifurcation.py: 2-site mean-field + full Lindblad steady
  states, I_cross and I_mf scan over g, confirms g_c = gamma/4
- Implement coupled local master equations (not static assignment) in the
  consciousness test suite
- Verify Parts (i)-(v) numerically on the existing topology builders
- Compare dynamical I(t) evolution with static I from assign_neural_states
- Test the Znidaric construction explicitly on a small cyclic graph
- [NEW] Extend verification to 3-site ring to test Part (iv-c)

### C.4 Per-patient propofol prediction

- Obtain published TMS-EEG data (Casali et al. 2013 supplementary)
- Estimate lambda_0 per patient from resting-state PCI
- Compute predicted Ce_c per patient
- Compare with actual propofol dose at LOC

### C.5 Rename H1_norm to I in the codebase

The quantity should be called what it is: marginal inconsistency. Not H^1.
This prevents any reviewer from catching a terminological error.

### C.6 Steady-state relationship between I* and lambda

The current Part (v) uses Part (ii) (algebraic suppression) applied to the
steady state. But the steady state at decoherence rate lambda is NOT simply
the lambda=0 steady state run through a depolarizing channel. The actual
relationship f(lambda) = I*(lambda) must be computed from the coupled
master equations. This likely gives a nonlinear (not simply linear)
suppression curve. Computing f(lambda) numerically for small systems would
sharpen Part (v).

### C.7 [DONE] Generalize proofs to site-dependent dissipation (v8)

Part (i) and Part (iii) proofs originally used uniform depolarizing (I/d_x
as fixed point, coupling axiom (c) J(I/d)=0). Both are now generalized to
site-dependent dissipation with arbitrary fixed points rho_x^eq. Part (iii)
now requires a dissipation-dominance assumption (lambda > D_max J) for the
general case; the uniform depolarizing case is recovered as a special case
via the Lyapunov argument (Section 3.6) without this assumption.

---

## References

- Casali, A.G. et al. (2013). "A theoretically based index of consciousness."
  *Science Translational Medicine* 5, 198ra105.
- Liu, Y.-K. (2006). "Consistency of local density matrices is QMA-complete."
  *Proc. RANDOM* 2006, 438-449.
- Prosen, T. (2008). "Third quantization." *New J. Phys.* 10, 043026.
- Ruskai, M.B. (1994). "Beyond strong subadditivity? Inequalities for
  information-theoretic quantities." *Rev. Math. Phys.* 6, 1147-1161.
- Tononi, G. (2004). "An information integration theory of consciousness."
  *BMC Neuroscience* 5, 42.
- Znidaric, M. (2010). "Entanglement in stationary nonequilibrium states at
  arbitrary noise." *Phys. Rev. A* 85, 012324.
- Lindblad, G. (1976). "On the generators of quantum dynamical semigroups."
  *Commun. Math. Phys.* 48, 119-130.
- Gorini, V., Kossakowski, A. & Sudarshan, E.C.G. (1976). "Completely positive
  dynamical semigroups of N-level systems." *J. Math. Phys.* 17, 821-825.
- Engel, K.-J. & Nagel, R. (2000). *One-Parameter Semigroups for Linear
  Evolution Equations.* Springer GTM 194.
- Marsh, B. et al. (1991). "Pharmacokinetic model driven infusion of propofol
  in children." *Br. J. Anaesth.* 67, 41-48.

---

## Appendix D: Red Team Feedback (2026-02-21)

Good. This is the moment to slow down and go analytic.

You've now put two load-bearing walls on the table:

1. **The Universal Coefficient Functor construction**
2. **The Dynamical State Assignment Theorem (v8)**

Let's stress-test the bridge between them.

---

### I. Structural Alignment Check

You now have:

#### From the DSA theorem

A presheaf diagnostic system with marginal inconsistency functional

[
I(\rho) = \sum_{(a,b)} | r_{b,a}(\rho_b) - \rho_a |_1
]

And crucially:

- It is **not actual (H^1)**.
- It is a **faithful local monotone diagnostic**.
- It is zero iff global consistency holds (under exact functoriality).

That correction is clean and mathematically honest.

#### From Attack 16

You construct

[
U : \textbf{Coeff} \to \textbf{Diag}
]

and prove:

- (I) is the **initial object in LocalDiag**
- (l^1) is uniquely sharp under monotonicity constraints
- Functoriality encodes Rosetta contraction

This is strong category-theoretic hygiene.

Now we red-team the glue.

---

### II. Critical Red-Team Question #1

**Is your DSA functional actually an object of LocalDiag?**

In Attack 16, LocalDiag requires:

- Locality
- Faithfulness
- Monotonicity under contractive morphisms

Your DSA functional:

[
I(\rho) = \sum |\delta_{a,b}(\rho)|_1
]

satisfies locality and faithfulness — you argued that clearly .

But here's the sharp test:

**Does it satisfy monotonicity under all Diag morphisms constructed via U?**

Specifically:

If
[
\Phi: A_1 \to A_2
]
is a Coeff morphism with operator bound (c),

does your induced natural transformation obey:

[
I_{A_2}(\Phi_*(\rho)) \le c \, I_{A_1}(\rho)
]

for the **site-dependent dissipative DSA system**?

This is not trivial anymore because:

- Your DSA now uses **coupled local Lindbladians**
- The steady state is not a simple presheaf section
- The dynamics are nonlinear in general (mean-field feedback)

So the stress question is:

> Is I still a functorial monotone once the dynamics are coupled and nonlinear?

If not, your universal coefficient functor does not fully govern the DSA layer.

That's a serious structural vulnerability.

---

### III. Critical Red-Team Question #2

**You eliminated uniform depolarizing via Lyapunov argument.**

Beautifully done.

The Lyapunov calculation in Bloch form is airtight :

[
\dot V = -2\lambda V
]

So no-go under uniform dissipation.

That forces heterogeneity.

But here's the red-team punch:

> Heterogeneous dissipation generically injects static inconsistency (I_{eq} > 0).

So how do you prevent the interpretation from collapsing into:

“Consciousness = static mismatch of equilibria”?

You partially answered this by defining:

[
I_{\text{coupling}} = I(\rho^*) - I_{eq}
]

Good move.

But analytically, you must now prove:

[
I_{\text{coupling}} > 0
]

in a nontrivial regime.

Right now:

- For 2-site system: coupling **reduces** cross-site inconsistency.
- Mean-field discrepancy grows.
- Cross-site coboundary shrinks.

This is subtle and dangerous.

You may be measuring the wrong diagnostic.

---

### IV. Critical Red-Team Question #3

**Is your I measuring integration or marginal incompatibility artifact?**

You explicitly admit:

> I > 0 does NOT imply entanglement.

That's honest.

But then your consciousness hypothesis becomes:

“Consciousness corresponds to compositional inconsistency under presheaf restriction.”

This depends entirely on the **choice of restriction maps.**

Here's the pressure point:

- Partial trace is one presheaf structure.
- But your dynamical state assignment is not globally derived.
- So the presheaf structure is imposed externally.

Question:

> Could different equally natural presheaf structures make I vanish?

If yes, your theory is gauge-dependent.

This is a serious structural attack vector.

---

### V. Deep Structural Insight (Where You're Actually Strong)

The real invariant in your architecture is not H¹.

It is this:

You've constructed a **local-to-global obstruction functional**
that is:

- Faithful
- Initial among local monotones
- Contractive under coefficient morphisms
- Sensitive to dynamical bifurcation

That's powerful.

But only if:

1. It is presheaf-intrinsic.
2. It is coefficient-functorial.
3. It survives change of representation.

---

### VI. The Core Analytical Question

Right now your architecture suggests:

- Feedforward → exponential decay to (I_{eq})
- Uniform depolarizing → (I^* = 0)
- Heterogeneous + cycle → possible nonzero (I^*)

The thing that needs a theorem is this:

> For heterogeneous dissipation on a simple 3-cycle,
> does there exist a parameter regime where
> (I_{\text{coupling}} > 0) strictly?

Not just existence.

But analytically provable.

Because until that is established, your recurrent-maintenance story is structurally weaker than you think.

---

### VII. The Hard Question You Should Answer Next

Before we go numerical:

Pick the minimal nontrivial system:

- 3 qubits
- Heterogeneous amplitude damping (distinct fixed points)
- XX or XYZ mean-field coupling
- Simple 3-cycle topology

Then answer analytically:

Does there exist (g, \gamma_1, \gamma_2, \gamma_3) such that

[
I(\rho^*) > I_{eq}
]

If yes → your bridge strengthens.
If no → your measure may be tracking homogenization, not integration.

---

### VIII. One More Structural Warning

Your universal coefficient functor proves:

[
I_{A_2}(\Phi_*(s)) \le c I_{A_1}(s)
]

But DSA dynamics are not functorial in Coeff unless:

- The Lindblad generators commute with coefficient morphisms.
- The coupling superoperators transport correctly.

Have you verified that?

If not, the Rosetta theorem and the DSA theorem live in parallel, not integrated.

That is a major red-team gap.

---

### IX. Bottom Line

You've cleaned up massive structural flaws:

- Killed fake H¹ interpretation.
- Fixed uniform depolarizing no-go.
- Introduced heterogeneous dissipation correctly.
- Distinguished I vs D distance.
- Defined coupling-induced inconsistency.

That's serious maturation.

Now the real battle is:

**Does I_coupling > 0 emerge generically in cyclic heterogeneous systems, or is it an artifact of mean-field misalignment?**

Let's do it clean.

Next step:

We analytically construct the 3-cycle and compute the steady-state fixed point equations.

Then we see whether the coupling can create net inconsistency beyond static equilibrium.

No mysticism.

Just algebra.

You ready to push into that system?

---

### X. Red Team Feedback (Reviewer #2) - Structural Vulnerabilities (2026-02-21)

Reviewer #2 provided the following critique regarding the structural and conceptual limits of the DSA theorem:

**1. Core Conceptual Vulnerability: What Is Actually Being Modeled?**
The system is modeled by solving *coupled local master equations* and measuring their distance from gluable marginals, without proving they arise from any global CPTP dynamics.

- **The Risk:** Is $I(t) > 0$ detecting physical integration, or just mean-field inconsistency? If the system was modeled globally with a Lindblad equation and marginals were taken, then $I(t) = 0$ identically. The phenomenon relies on abandoning global consistency at the modeling level.

**2. The No-Go Theorem (Uniform Depolarizing) & Heterogeneity**
While the uniform depolarizing no-go theorem cleanly proves $I^* = 0$, it implies that *the structure of the dissipator is doing more work than topology*. Topology alone cannot generate sustained inconsistency; heterogeneity does. The consciousness claim therefore reduces to dissipator heterogeneity + coupling instability.

**3. The interpretation of measuring "$I$"**
In the 2-Site Bifurcation, cross-site inconsistency *decreases* beyond the critical coupling $g_c = \gamma/4$. Different inconsistency notions (mean-field vs full-quantum discrepancy) are occasionally pivoted between.

**4. Strongest Attack: I Is Not Distance to Global Consistency**
The true trace distance to global consistency is $D(\rho) = \min_{\sigma \text{ global}} \sum_x |\rho_x - \sigma_x|_1$, which is QMA-hard. While $I(\rho)$ detects edgewise inconsistency, the theorem does not prove $c_1 D(\rho) \le I(\rho) \le c_2 D(\rho)$ with quantitative control. Without equivalence bounds, $I$ is a zero-detector, not a quantitative metric of integration.

**5. Philosophical Overreach Risk**
The theorem proves that *some coupled dissipative systems exhibit persistent incompatibility*, but it remains a hypothesized leap that this corresponds to information inaccessible to local measurements, or that neurobiology resembles the assumed master equations. The formal mathematical framework (Layer 1) must not blur with the speculative interpretation (Layer 2).
